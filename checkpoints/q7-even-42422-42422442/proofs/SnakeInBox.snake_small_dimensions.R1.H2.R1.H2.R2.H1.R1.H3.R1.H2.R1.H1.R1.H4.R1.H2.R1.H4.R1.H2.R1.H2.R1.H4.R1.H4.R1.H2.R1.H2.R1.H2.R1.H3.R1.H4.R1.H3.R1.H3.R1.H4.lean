import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
private def s36529 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293449) (lf 1153029266813255702) (lf 57349)) (node (lf 794653) (lf 963869282075697204) (lf 794653) (lf 794653)) (node (lf 4362575925) (lf 9371810775139363586092) (lf 4362575925) (lf 4362575925)) (node (lf 1810635) (lf 1130533261190987832) (lf 1810635) (lf 1810635))) (node (node (lf 10268778631) (lf 3293511) (lf 9002839867066505691184) (lf 10268778631)) (node (lf 1044936279761125512) (lf 7084252369413516525592) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 117111747322053) (lf 8265105220901695832128) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892547) (lf 1130538762775740532) (lf 1892547) (lf 1892547))) (node (node (lf 5436219401) (lf 3473789) (lf 1153051260133146692) (lf 5436219401)) (node (lf 8781505959783715651726) (lf 8265105198911463276568) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827939109294114947084) (lf 1062934733606715404) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9224444023324234301610) (lf 1153035862943596552) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 6715326495144419672198) (lf 1008892084880695324) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802102669463) (lf 7527046288075924013086) (lf 135802102669463) (lf 135802102669463)) (node (lf 64327135043605) (lf 140754333909014) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826975162455) (lf 8707800029585975410702) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 1335443) (lf 3473695) (lf 6789149506826970382372) (lf 1335443)) (node (lf 10773348927598900822020) (lf 900825489529700416) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 864795044384964764) (lf 7379562416274619760686) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 794717) (lf 1071964473856475204) (lf 794717) (lf 794717))) (node (node (lf 5167620109) (lf 3408215) (lf 8781695110963702595632) (lf 5167620109)) (node (lf 24741897609229) (lf 8264852997332330070040) (lf 24741897609229) (lf 24741897609229)) (node (lf 8486466154191170060422) (lf 698139315229851656) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564549) (lf 7674512142180183867400) (lf 7852564549) (lf 7852564549))) (node (node (lf 46731190542357) (lf 774708756306296856) (lf 1153049061915164752) (lf 46731190542357)) (node (lf 12953460911) (lf 7084324429206577840156) (lf 12953460911) (lf 12953460911)) (node (lf 8117504253868195217548) (lf 1130511268139532302) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735147) (lf 7674512144379207122956) (lf 8523735147) (lf 8523735147))) (node (node (lf 3825410057) (lf 864780749256523806) (lf 3825410057) (lf 3825410057)) (node (lf 1405158271937331224) (lf 7379508364282998194206) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 9003002017000365523092) (lf 1130537657895387172) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249001705) (lf 7674584206371291693076) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 13221568645) (lf 3359023) (lf 8560226089090658467876) (lf 13221568645)) (node (lf 10847144912192639614982) (lf 918844280247222339) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12819292335) (lf 9371765743541136310324) (lf 12819292335) (lf 12819292335)) (node (lf 8523620447) (lf 1130538759688732742) (lf 8523620447) (lf 8523620447))) (node (node (lf 1171471) (lf 3514795) (lf 7674737348549831868472) (lf 1171471)) (node (lf 103915728511117) (lf 7895990173451506008088) (lf 103915728511117) (lf 103915728511117)) (node (lf 13490512069) (lf 891797947497889800) (lf 13490512069) (lf 13490512069)) (node (lf 7986815079) (lf 7305658325498614562824) (lf 7986815079) (lf 7986815079))) (node (node (lf 117108525670533) (lf 954846689523949592) (lf 1153056760375722092) (lf 117108525670533)) (node (lf 64324987412517) (lf 8264952078723155656732) (lf 64324987412517) (lf 64324987412517)) (node (lf 16040681615) (lf 1130493676355878932) (lf 16040681615) (lf 16040681615)) (node (lf 7449944145) (lf 8707800028486463782924) (lf 7449944145) (lf 7449944145))) (node (node (lf 1269899) (lf 878297596391964716) (lf 1269899) (lf 1269899)) (node (lf 1515701) (lf 7527172388865490616350) (lf 1515701) (lf 1515701)) (node (lf 118211661586583) (lf 1130534359494672422) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056427) (lf 9076680871163843870740) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4764917767) (lf 3391803) (lf 1153018272770555942) (lf 4764917767)) (node (lf 12416508041) (lf 963886874261880899) (lf 12416508041) (lf 12416508041)) (node (lf 1153027620231151792) (lf 9371846809433940754486) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15101321425) (lf 1130533264412213352) (lf 15101321425) (lf 15101321425))) (node (node (lf 3288457229) (lf 3482023) (lf 1153052358839484472) (lf 3288457229)) (node (lf 61026049777679) (lf 7527136356769936703512) (lf 61026049777679) (lf 61026049777679)) (node (lf 15638012041) (lf 698136016963354636) (lf 15638012041) (lf 15638012041)) (node (lf 16577781959) (lf 7305793433487435923464) (lf 16577781959) (lf 16577781959))) (node (node (lf 84023517438318590189256710) (lf 810737553593761820) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002857885867424645268) (lf 8265042150715703230492) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 663629) (lf 140747891441684) (lf 663629) (lf 663629)) (node (lf 9224480056519836713138) (lf 8781388847497343172622) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 999903581552459918) (lf 819750794189783086) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1548467) (lf 7895990184446622285868) (lf 1548467) (lf 1548467)) (node (lf 1745049) (lf 1062946279485440048) (lf 1745049) (lf 1745049)) (node (lf 9408965512754617893054) (lf 8560027923010472411158) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1106053) (lf 3358995) (lf 8560226081394077073430) (lf 1106053)) (node (lf 794689) (lf 1144013269854871604) (lf 794689) (lf 794689)) (node (lf 4094074925) (lf 8265096202707324796972) (lf 4094074925) (lf 4094074925)) (node (lf 1827019) (lf 140749837656120) (lf 1827019) (lf 1827019))) (node (node (lf 13490135177) (lf 3457353) (lf 8707746005082144538672) (lf 13490135177)) (node (lf 3154485291) (lf 7895909108658213191704) (lf 3154485291) (lf 3154485291)) (node (lf 8412634141899923931268) (lf 8265096218100487585864) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925283) (lf 6493884492663606050824) (lf 1925283) (lf 1925283))) (node (node (lf 1543675923) (lf 3383707) (lf 9076734941847163109446) (lf 1543675923)) (node (lf 35737416622125) (lf 6420178592157042720796) (lf 35737416622125) (lf 35737416622125)) (node (lf 130306155323595) (lf 1098963530625744908) (lf 130306155323595) (lf 130306155323595)) (node (lf 892973) (lf 1153049057083326472) (lf 892973) (lf 892973))) (node (node (lf 7896026205551489900678) (lf 1144003926019784732) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076653869361651925158) (lf 9371720695450234617886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14295916741) (lf 1130504672546062372) (lf 14295916741) (lf 14295916741)) (node (lf 16577880247) (lf 9076861011850404134926) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 872488965) (lf 3260709) (lf 7231916400593078714404) (lf 872488965)) (node (lf 12148056197) (lf 918841539252813888) (lf 12148056197) (lf 12148056197)) (node (lf 4362592287) (lf 8265006131814288850990) (lf 4362592287) (lf 4362592287)) (node (lf 761933) (lf 1130538759554515012) (lf 761933) (lf 761933))) (node (node (lf 112710479093899) (lf 3539287) (lf 9076861030542101807152) (lf 112710479093899)) (node (lf 59926403915789) (lf 7084324427007554584600) (lf 59926403915789) (lf 59926403915789)) (node (lf 40136939708425) (lf 738675560167014408) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443580645) (lf 6124994647185017716744) (lf 16443580645) (lf 16443580645))) (node (node (lf 83418980840614172431630340) (lf 878297595049787416) (lf 1153051260938453072) (lf 83418980840614172431630340)) (node (lf 3691421747) (lf 7895981168451274506268) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898083468) (lf 1044920335231418382) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735087) (lf 8707610877302113878028) (lf 8523735087) (lf 8523735087))) (node (node (lf 10268893321) (lf 918841536971112478) (lf 10268893321) (lf 10268893321)) (node (lf 101717107974297) (lf 7084369466302363254814) (lf 101717107974297) (lf 101717107974297)) (node (lf 12617996332616565440534) (lf 1130500274633703462) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2023609) (lf 9002803822876323872788) (lf 2023609) (lf 2023609)))) (node (node (node (lf 11074183301) (lf 3506479) (lf 9076734923155465437220) (lf 11074183301)) (node (lf 15503646887) (lf 963880284506996808) (lf 15503646887) (lf 15503646887)) (node (lf 17114325167) (lf 8265006135112823734324) (lf 17114325167) (lf 17114325167)) (node (lf 8523603999) (lf 1044949473161969744) (lf 8523603999) (lf 8523603999))) (node (node (lf 3154370575) (lf 3309923) (lf 1153030368606601272) (lf 3154370575)) (node (lf 6936768500368374268044) (lf 7084360455804573614104) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912455614601) (lf 1044920334828765192) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449927751) (lf 7674638242969750470664) (lf 7449927751) (lf 7449927751))) (node (node (lf 7822122132367603810436) (lf 1008889885857701912) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 64324987297813) (lf 7822239228152575868956) (lf 64324987297813) (lf 64324987297813)) (node (lf 1071978771065159878) (lf 1130504671472320532) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 7315726385) (lf 9076861010750892507148) (lf 7315726385) (lf 7315726385))) (node (node (lf 846763051944411276) (lf 864785690951942188) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953526425) (lf 9371846796239801221150) (lf 12953526425) (lf 12953526425)) (node (lf 15101255893) (lf 828759092217905179) (lf 15101255893) (lf 15101255893)) (node (lf 208914457788476) (lf 1153030366190682132) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 11208302727) (lf 3375425) (lf 8707800042780114944038) (lf 11208302727)) (node (lf 11879620745) (lf 1008923970718318659) (lf 11879620745) (lf 11879620745)) (node (lf 581699) (lf 8265096208204882935862) (lf 581699) (lf 581699)) (node (lf 17248821457) (lf 140753058881640) (lf 17248821457) (lf 17248821457))) (node (node (lf 5435940873) (lf 3342709) (lf 8707755023276515573828) (lf 5435940873)) (node (lf 91277957943850287122169870) (lf 9371810764144247308312) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13758980235) (lf 1130494775330652172) (lf 13758980235) (lf 13758980235)) (node (lf 1908841) (lf 9002893888271801679880) (lf 1908841) (lf 1908841))) (node (node (lf 100615582834835) (lf 864780749122306076) (lf 100615582834835) (lf 100615582834835)) (node (lf 65424767508519) (lf 8265060165114212745244) (lf 65424767508519) (lf 65424767508519)) (node (lf 794705) (lf 1130500273559961622) (lf 794705) (lf 794705)) (node (lf 7852564533) (lf 6494001589552452780046) (lf 7852564533) (lf 7852564533))) (node (node (lf 4362330141) (lf 918841538044854318) (lf 4362330141) (lf 4362330141)) (node (lf 1564851) (lf 7527082324569524437036) (lf 1564851) (lf 1564851)) (node (lf 1646745) (lf 1098975073886666779) (lf 1646745) (lf 1646745)) (node (lf 17248821441) (lf 7231916392896497319958) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1597573) (lf 3326231) (lf 1153035863883120662) (lf 1597573)) (node (lf 1368227) (lf 900827140072210486) (lf 1368227) (lf 1368227)) (node (lf 499757) (lf 7084360467899201519662) (lf 499757) (lf 499757)) (node (lf 2056403) (lf 1130512371275055172) (lf 2056403) (lf 2056403))) (node (node (lf 11476770955) (lf 3457357) (lf 8707755012281399296048) (lf 11476770955)) (node (lf 11745468587) (lf 6420178589958019465240) (lf 11745468587) (lf 11745468587)) (node (lf 12027736550504451858498) (lf 9371900864724097204300) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 8929278100447367282850) (lf 8707493781512778776584) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 14161191059) (lf 3506559) (lf 1153049061244076102) (lf 14161191059)) (node (lf 4362477615) (lf 7379409283991684235292) (lf 4362477615) (lf 4362477615)) (node (lf 130306155323589) (lf 140754333827084) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307497500845) (lf 1153051256106614792) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13745439023113) (lf 878296495940796446) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653868811560468630) (lf 7379481342685233922078) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832804037) (lf 1130512369127571492) (lf 14832804037) (lf 14832804037)) (node (lf 16577781975) (lf 6789077440436839301140) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 2483134469) (lf 3211559) (lf 8707655926492527198244) (lf 2483134469)) (node (lf 125906229502117) (lf 963875879145463872) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341879) (lf 8265096203806836424750) (lf 8523341879) (lf 8523341879)) (node (lf 15101305037) (lf 1130517868967493702) (lf 15101305037) (lf 15101305037))) (node (node (lf 112711552835717) (lf 3473755) (lf 1153056756349190192) (lf 112711552835717)) (node (lf 90673421238059478307651596) (lf 8264916047727113371672) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729796874309) (lf 792718755695558664) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676933) (lf 7674521149379438624776) (lf 15906676933) (lf 15906676933))) (node (node (lf 117108525670547) (lf 864780748853870616) (lf 8781713156148537688168) (lf 117108525670547)) (node (lf 16308936883) (lf 7527055294175667142684) (lf 16308936883) (lf 16308936883)) (node (lf 14966988999) (lf 1071941932995690510) (lf 14966988999) (lf 14966988999)) (node (lf 17114718439) (lf 8781442889593360089100) (lf 17114718439) (lf 17114718439))) (node (node (lf 12416393353) (lf 963877533244899358) (lf 12416393353) (lf 12416393353)) (node (lf 12953526455) (lf 8264961087021922041886) (lf 12953526455) (lf 12953526455)) (node (lf 14430134471) (lf 1130512369261789222) (lf 14430134471) (lf 14430134471)) (node (lf 2007273) (lf 7674674278363839266836) (lf 2007273) (lf 2007273)))) (node (node (node (lf 1006706695) (lf 3424567) (lf 1153052357497307172) (lf 1006706695)) (node (lf 8486322024707295297670) (lf 1144024269602144328) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4362543153) (lf 8265096207105371308084) (lf 4362543153) (lf 4362543153)) (node (lf 1827031) (lf 1071971070926241872) (lf 1827031) (lf 1827031))) (node (node (lf 11745222795) (lf 3260777) (lf 9002947957855609290808) (lf 11745222795)) (node (lf 8707709974640019669132) (lf 9371756720948718764056) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027399365) (lf 1071941932593037320) (lf 14027399365) (lf 14027399365)) (node (lf 6912794663) (lf 1153018270757289992) (lf 6912794663) (lf 6912794663))) (node (node (lf 7822230220957885309060) (lf 1144021517937393688) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101716973625493) (lf 7527136358968959959068) (lf 101716973625493) (lf 101716973625493)) (node (lf 1071978771065127054) (lf 1130517865612050452) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1657385143260282928) (lf 6493929531958414721038) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 8117414155484147122316) (lf 918841537910636588) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 499739) (lf 8265096195010743402526) (lf 499739) (lf 499739)) (node (lf 1843415) (lf 1130511270421233712) (lf 1843415) (lf 1843415)) (node (lf 1720444884563509310) (lf 1153035863748902932) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 13355835527) (lf 3547567) (lf 9076861025044543668262) (lf 13355835527)) (node (lf 15637717129) (lf 1144037461594194016) (lf 15637717129) (lf 15637717129)) (node (lf 1630403) (lf 7896107289032050409536) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 1130534364192292972) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 106505) (lf 3342711) (lf 8707800059272789360708) (lf 106505)) (node (lf 131403519221927) (lf 8265042148516679974936) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535388921869) (lf 882790748511567884) (lf 44535388921869) (lf 44535388921869)) (node (lf 1908937) (lf 8560181037701221892104) (lf 1908937) (lf 1908937))) (node (node (lf 100615582834823) (lf 900827138327379996) (lf 100615582834823) (lf 100615582834823)) (node (lf 65424633159703) (lf 8265105201110486532124) (lf 65424633159703) (lf 65424633159703)) (node (lf 123159329734856) (lf 936833944711200790) (lf 123159329734856) (lf 123159329734856)) (node (lf 16443662517) (lf 7674638246268285353998) (lf 16443662517) (lf 16443662517))) (node (node (lf 6509813785) (lf 819754099167117364) (lf 6509813785) (lf 6509813785)) (node (lf 1466539) (lf 7822239236948668891180) (lf 1466539) (lf 1466539)) (node (lf 761883) (lf 140749300785200) (lf 761883) (lf 761883)) (node (lf 3318163) (lf 7231952421693516349462) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597575) (lf 3490077) (lf 1153051257046138902) (lf 1597575)) (node (lf 29140078338053) (lf 1008906383028650038) (lf 29140078338053) (lf 29140078338053)) (node (lf 12953559197) (lf 7379517380278345973806) (lf 12953559197) (lf 12953559197)) (node (lf 9224371956932425629850) (lf 1044942876092203076) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 7453250302387237781643) (lf 3424597) (lf 8707800048277673082928) (lf 7453250302387237781643)) (node (lf 15772016811) (lf 7379409281792660979736) (lf 15772016811) (lf 15772016811)) (node (lf 14430052551) (lf 9371954913417183887446) (lf 14430052551) (lf 14430052551)) (node (lf 7047258181) (lf 5534689829625983565832) (lf 7047258181) (lf 7047258181))) (node (node (lf 1220629) (lf 878287699444989976) (lf 8707908152260916215888) (lf 1220629)) (node (lf 401453) (lf 8264852999531353325596) (lf 401453) (lf 401453)) (node (lf 130306960629957) (lf 792718756098211854) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307833036972) (lf 6051171644292049518604) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 31337759301641) (lf 810734798842003486) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953558553) (lf 8264925058224903012382) (lf 35737953558553) (lf 35737953558553)) (node (lf 16443416725) (lf 1062939682415673380) (lf 16443416725) (lf 16443416725)) (node (lf 17249001717) (lf 8559964871516177481748) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 4630814725) (lf 3326247) (lf 7674674287159932289060) (lf 4630814725)) (node (lf 56628540203047) (lf 1008913531800387648) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953575607) (lf 7084369478396991160372) (lf 12953575607) (lf 12953575607)) (node (lf 14832738461) (lf 1130533262130511942) (lf 14832738461) (lf 14832738461))) (node (node (lf 918828891447050372) (lf 3408225) (lf 8707746009480191049784) (lf 918828891447050372)) (node (lf 95119232770189) (lf 7084333434206809341976) (lf 95119232770189) (lf 95119232770189)) (node (lf 12101424440460528091144) (lf 882780298318929928) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15369543845) (lf 6493992579054663139336) (lf 15369543845) (lf 15369543845))) (node (node (lf 117108525703317) (lf 918823944382414872) (lf 1153052362060709992) (lf 117108525703317)) (node (lf 1482805) (lf 6715425576528734748700) (lf 1482805) (lf 1482805)) (node (lf 14966988943) (lf 140747891392526) (lf 14966988943) (lf 14966988943)) (node (lf 1144045712696983726) (lf 8781478918390379118604) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 221203) (lf 1144003926154002462) (lf 221203) (lf 221203)) (node (lf 12953526453) (lf 7822284265248361283614) (lf 12953526453) (lf 12953526453)) (node (lf 14967038103) (lf 1130531060959739942) (lf 14967038103) (lf 14967038103)) (node (lf 1908921) (lf 7305793440084505690132) (lf 1908921) (lf 1908921)))) (node (node (node (lf 1543626759) (lf 3211577) (lf 7674638259462424887334) (lf 1543626759)) (node (lf 15637733541) (lf 1008918477656555596) (lf 15637733541) (lf 15637733541)) (node (lf 141300197695665) (lf 7527136373262611120182) (lf 141300197695665) (lf 141300197695665)) (node (lf 1826975) (lf 1107999867945271376) (lf 1826975) (lf 1826975))) (node (node (lf 11745353871) (lf 3285391) (lf 1153049060304551992) (lf 11745353871)) (node (lf 61026184060967) (lf 7822239225953552613400) (lf 61026184060967) (lf 61026184060967)) (node (lf 13490495625) (lf 1107970729612066824) (lf 13490495625) (lf 13490495625)) (node (lf 15638257831) (lf 8560117987306438590472) (lf 15638257831) (lf 15638257831))) (node (node (lf 47832447000599) (lf 774708756574732316) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857885867424759972) (lf 9371810766343270563868) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5436448841) (lf 1071941933398343700) (lf 5436448841) (lf 5436448841)) (node (lf 16443662547) (lf 7231862345302922264590) (lf 16443662547) (lf 16443662547))) (node (node (lf 105014031999119) (lf 1008913530458210348) (lf 105014031999119) (lf 105014031999119)) (node (lf 417835) (lf 9371954882630858309662) (lf 417835) (lf 417835)) (node (lf 1843413) (lf 1130517867491098672) (lf 1843413) (lf 1843413)) (node (lf 141304358887615) (lf 6125057705276382412822) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 7305658333200028598407) (lf 3342661) (lf 7674674293757002055728) (lf 7305658333200028598407)) (node (lf 15637880969) (lf 6346382606463792283672) (lf 15637880969) (lf 15637880969)) (node (lf 46734412161093) (lf 7896125303430559924288) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876163) (lf 140754334613612) (lf 1876163) (lf 1876163))) (node (node (lf 663565) (lf 3375485) (lf 8707908145663846449220) (lf 663565)) (node (lf 131403384938639) (lf 8265060162915189489688) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928551661581) (lf 936833944040112140) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 8560226073697495678984) (lf 16040960235) (lf 16040960235))) (node (node (lf 118208171532435) (lf 954848888547205148) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104730988573316399126) (lf 6641602572536254922782) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16309215443) (lf 1130533258909286422) (lf 16309215443) (lf 16309215443)) (node (lf 1103514964915290292) (lf 9076590795872761413646) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 237593) (lf 900827139937992756) (lf 237593) (lf 237593)) (node (lf 2056363) (lf 7527136367765052981292) (lf 2056363) (lf 2056363)) (node (lf 680011) (lf 936849887965347896) (lf 680011) (lf 680011)) (node (lf 3514795) (lf 7674728322658879438870) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155653) (lf 3326217) (lf 7674737329858134196246) (lf 155653)) (node (lf 6510092317) (lf 1008905283517022260) (lf 6510092317) (lf 6510092317)) (node (lf 4362575917) (lf 7527172396562072010796) (lf 4362575917) (lf 4362575917)) (node (lf 2056413) (lf 1130534360702631992) (lf 2056413) (lf 2056413))) (node (node (lf 13490004103) (lf 3342663) (lf 9076626843361478115376) (lf 13490004103)) (node (lf 1044936280432230536) (lf 7379400274593406222360) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 117111747289221) (lf 9371909865326282195008) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892515) (lf 140753864188020) (lf 1892515) (lf 1892515))) (node (node (lf 663601) (lf 3506557) (lf 1153052359644790852) (lf 663601)) (node (lf 8781505959783715618958) (lf 9371909843336049639448) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344827939107644646129676) (lf 1130533258238197772) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941613) (lf 8707908112678497615880) (lf 1941613) (lf 1941613))) (node (node (lf 7895918115861830975622) (lf 1008895937198424092) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135801968418967) (lf 7822194193255813709854) (lf 135801968418967) (lf 135801968418967)) (node (lf 12544308438262509879364) (lf 1130494776941264932) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 69826975031351) (lf 8781587005880947834894) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1597587) (lf 3490079) (lf 7305658340891777351716) (lf 1597587)) (node (lf 12148121765) (lf 900827140743299136) (lf 12148121765) (lf 12148121765)) (node (lf 1564735) (lf 7527136368864564609070) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 1130534361507938372) (lf 6241820749) (lf 6241820749))) (node (node (lf 5167751181) (lf 3424599) (lf 1153049059767681072) (lf 5167751181)) (node (lf 26941055082509) (lf 9371657641756916432920) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646665) (lf 1130484879457419272) (lf 1646665) (lf 1646665)) (node (lf 7852564517) (lf 8559955857719852957704) (lf 7852564517) (lf 7852564517))) (node (node (lf 46732801155093) (lf 774702703288090648) (lf 8781713142954398154832) (lf 46732801155093)) (node (lf 12953460909) (lf 7379472334386467536924) (lf 12953460909) (lf 12953460909)) (node (lf 8707800064226900869260) (lf 1130512367651176462) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449960495) (lf 6493929530858903093260) (lf 7449960495) (lf 7449960495))) (node (node (lf 84122774184073) (lf 864777994370547742) (lf 84122774184073) (lf 84122774184073)) (node (lf 1405158271937314840) (lf 7822230222052832739358) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1761367) (lf 1130538757407031332) (lf 1761367) (lf 1761367)) (node (lf 2105591) (lf 6789194534027151147028) (lf 2105591) (lf 2105591)))) (node (node (node (lf 10000375941) (lf 3408175) (lf 8707800041680603316260) (lf 10000375941)) (node (lf 12282355879) (lf 918844288233209928) (lf 12282355879) (lf 12282355879)) (node (lf 12819292319) (lf 7527136372163099492404) (lf 12819292319) (lf 12819292319)) (node (lf 6510338079) (lf 140750776483867) (lf 6510338079) (lf 6510338079))) (node (node (lf 2080497675) (lf 3162467) (lf 8560181064089500958776) (lf 2080497675)) (node (lf 130304812916909) (lf 8264925054926368129048) (lf 130304812916909) (lf 130304812916909)) (node (lf 128106595147973) (lf 1130512367248523272) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274567) (lf 8707610875103090622472) (lf 7047274567) (lf 7047274567))) (node (node (lf 117110136348821) (lf 954870333587488792) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339638464533) (lf 9371756723147742019612) (lf 31339638464533) (lf 31339638464533)) (node (lf 16040845511) (lf 1130494775867523092) (lf 16040845511) (lf 16040845511)) (node (lf 7449944113) (lf 8781587004781436207116) (lf 7449944113) (lf 7449944113))) (node (node (lf 1286173) (lf 810742501865848876) (lf 1286173) (lf 1286173)) (node (lf 12416622745) (lf 7822320294045380313118) (lf 12416622745) (lf 12416622745)) (node (lf 135804116164759) (lf 1130537658029604902) (lf 135804116164759) (lf 135804116164759)) (node (lf 208914994790492) (lf 7674737328758622568468) (lf 208914994790492) (lf 208914994790492)))) (node (node (node (lf 4765048839) (lf 3473723) (lf 7674737338654227218470) (lf 4765048839)) (node (lf 15637880999) (lf 1008922871206674499) (lf 15637880999) (lf 15637880999)) (node (lf 1153027620231119024) (lf 7896125297933001785398) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 17248821471) (lf 1130534363923857512) (lf 17248821471) (lf 17248821471))) (node (node (lf 5435940877) (lf 3195253) (lf 1153056756886061112) (lf 5435940877)) (node (lf 91276186993368266130636814) (lf 7822284261949826400280) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8560226109437932765320) (lf 698139315498287116) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577781927) (lf 7674728314962298044424) (lf 16577781927) (lf 16577781927))) (node (node (lf 84023517546404981246148614) (lf 810733699330375708) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1499191) (lf 9371846795140289593372) (lf 1499191) (lf 1499191)) (node (lf 6510223433) (lf 140754333892628) (lf 6510223433) (lf 6510223433)) (node (lf 2007157) (lf 9002749776382260445198) (lf 2007157) (lf 2007157))) (node (node (lf 8191210140077751713934) (lf 864786796906020910) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1548459) (lf 8264925065921484406828) (lf 1548459) (lf 1548459)) (node (lf 1843401) (lf 1130533260654116912) (lf 1843401) (lf 1843401)) (node (lf 17249067233) (lf 6494001593950499291158) (lf 17249067233) (lf 17249067233))))) (node (node (node (node (lf 1138821) (lf 3277077) (lf 8707800033984021921814) (lf 1138821)) (node (lf 303139) (lf 864791194952532022) (lf 303139) (lf 303139)) (node (lf 4094074909) (lf 9371900847131911159852) (lf 4094074909) (lf 4094074909)) (node (lf 2056415) (lf 140754334187576) (lf 2056415) (lf 2056415))) (node (node (lf 900803497552822404) (lf 3375437) (lf 8781532981377116962864) (lf 900803497552822404)) (node (lf 3020251147) (lf 8264843990133075312664) (lf 3020251147) (lf 3020251147)) (node (lf 8412670170696942895236) (lf 8265105225299742343240) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990851) (lf 6789032397843495747592) (lf 1990851) (lf 1990851))) (node (node (lf 82814444134824463330082835) (lf 3408255) (lf 1153035867104346182) (lf 82814444134824463330082835)) (node (lf 3288719405) (lf 6641539521041959993372) (lf 3288719405) (lf 3288719405)) (node (lf 114912724082829) (lf 1130537656284774412) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315497005) (lf 8781713103371979554824) (lf 7315497005) (lf 7315497005))) (node (node (lf 7896026205551422750854) (lf 1144000075715338268) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651925142) (lf 6641611579735509680158) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14295916693) (lf 882795697320525860) (lf 14295916693) (lf 14295916693)) (node (lf 17114783975) (lf 1153051256509267982) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1409359877) (lf 3309861) (lf 7305703376888051138596) (lf 1409359877)) (node (lf 15369412773) (lf 954868685058244672) (lf 15369412773) (lf 15369412773)) (node (lf 8523358271) (lf 9371810776238875213870) (lf 8523358271) (lf 8523358271)) (node (lf 6241755165) (lf 140750642962500) (lf 6241755165) (lf 6241755165))) (node (node (lf 112711552835723) (lf 3359067) (lf 1153051258790969392) (lf 112711552835723)) (node (lf 90671650296583557193433100) (lf 7379472332187444281368) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57729796874311) (lf 1130493675550572552) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241477) (lf 6789077433839769534472) (lf 15638241477) (lf 15638241477))) (node (node (lf 86321931657363) (lf 810737553325326360) (lf 1153052360450097232) (lf 86321931657363)) (node (lf 7717969971) (lf 8264916049926136627228) (lf 7717969971) (lf 7717969971)) (node (lf 14027415751) (lf 1130531059349127182) (lf 14027415751) (lf 14027415751)) (node (lf 17114718443) (lf 6789194529629104635916) (lf 17114718443) (lf 17114718443))) (node (node (lf 12416393367) (lf 954849988058832926) (lf 12416393367) (lf 12416393367)) (node (lf 12416639157) (lf 7379517371482252951582) (lf 12416639157) (lf 12416639157)) (node (lf 12618104422856248672278) (lf 1130504672680280102) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17248985321) (lf 1153018271562596372) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 13221666949) (lf 3424565) (lf 1153035864822644772) (lf 13221666949)) (node (lf 15503515783) (lf 1008916274136809539) (lf 15503515783) (lf 15503515783)) (node (lf 17114325151) (lf 9371810779537410097204) (lf 17114325151) (lf 17114325151)) (node (lf 1843423) (lf 1130531063778312272) (lf 1843423) (lf 1843423))) (node (node (lf 9961448981879698046982) (lf 3342691) (lf 8560226100085774745656) (lf 9961448981879698046982)) (node (lf 8707709976289488486564) (lf 7379508360984463310872) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15638012103) (lf 1130531058946473992) (lf 15638012103) (lf 15638012103)) (node (lf 7449927719) (lf 8707655911099364409352) (lf 7449927719) (lf 7449927719))) (node (node (lf 7822230220957885309074) (lf 1008913529116033048) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93091568025198314593337364) (lf 7896026204447548293148) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 999913480043151502) (lf 1130511268542185492) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 7315529777) (lf 1153051256375050252) (lf 7315529777) (lf 7315529777))) (node (node (lf 990878240020267148) (lf 878307491996762156) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1515673) (lf 7896125284738862252062) (lf 1515673) (lf 1515673)) (node (lf 14430150857) (lf 828759098861748272) (lf 14430150857) (lf 14430150857)) (node (lf 1711431637323710524) (lf 8560226080294565445652) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 13355786375) (lf 3408193) (lf 8781587019075087368230) (lf 13355786375)) (node (lf 15637815461) (lf 1008923977362178134) (lf 15637815461) (lf 15637815461)) (node (lf 614467) (lf 8265105215404137693238) (lf 614467) (lf 614467)) (node (lf 1153045214564942032) (lf 140754334580840) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 401423) (lf 3162487) (lf 9076689904751377694788) (lf 401423)) (node (lf 91277957943850287122137102) (lf 7527172385566955733016) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1925323) (lf 792718755963994124) (lf 1925323) (lf 1925323)) (node (lf 1621353597059760200) (lf 9076680864566774104072) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 87421443301511) (lf 864776894858919964) (lf 87421443301511) (lf 87421443301511)) (node (lf 65424767508503) (lf 7896161312436369653788) (lf 65424767508503) (lf 65424767508503)) (node (lf 14027432137) (lf 1130504671606538262) (lf 14027432137) (lf 14027432137)) (node (lf 7852433461) (lf 6789194530728616263694) (lf 7852433461) (lf 7852433461))) (node (node (lf 6509813789) (lf 1008901980485435427) (lf 6509813789) (lf 6509813789)) (node (lf 1564843) (lf 7822230229749414133804) (lf 1564843) (lf 1564843)) (node (lf 1008923978503880856) (lf 1130537658700693552) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 141304291655872) (lf 7674638250666331865110) (lf 141304291655872) (lf 141304291655872))))) (node (node (node (node (lf 1138823) (lf 3375389) (lf 8707908120375079010326) (lf 1138823)) (node (lf 1400995) (lf 918834384642531382) (lf 1400995) (lf 1400995)) (node (lf 499741) (lf 7822230230848925761582) (lf 499741) (lf 499741)) (node (lf 1728667) (lf 936856480001851419) (lf 1728667) (lf 1728667))) (node (node (lf 13624254603) (lf 3490125) (lf 8781541988576371720240) (lf 13624254603)) (node (lf 11611234443) (lf 6641539518842936737816) (lf 11611234443) (lf 11611234443)) (node (lf 12027736542807803314182) (lf 8265105227498765598796) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1876069) (lf 1152998479547695112) (lf 1876069) (lf 1876069))) (node (node (lf 12013723795) (lf 3539327) (lf 9076861042636729712710) (lf 12013723795)) (node (lf 401455) (lf 7526983236581629083676) (lf 401455) (lf 401455)) (node (lf 114912724033677) (lf 1130485979371716622) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307833233612) (lf 1153052355618258952) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 31337759301653) (lf 783715955963707422) (lf 31337759301653) (lf 31337759301653)) (node (lf 1515577) (lf 7527055295275178770462) (lf 1515577) (lf 1515577)) (node (lf 14832803989) (lf 936838892849070116) (lf 14832803989) (lf 14832803989)) (node (lf 16577781943) (lf 7231799298206673846292) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4630618117) (lf 3227943) (lf 8781442902787499622436) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 963877535526600768) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228243487) (lf 9371900848231422787630) (lf 4228243487) (lf 4228243487)) (node (lf 15101304989) (lf 1044943975603830854) (lf 15101304989) (lf 15101304989))) (node (node (lf 112711552966797) (lf 3490139) (lf 7305793459875714990136) (lf 112711552966797)) (node (lf 90673421238059478307602444) (lf 9371720692151699734552) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535120437257) (lf 1130500272620437512) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676901) (lf 8559964864919107715080) (lf 15906676901) (lf 15906676901))) (node (node (lf 117110136283283) (lf 864774695835664408) (lf 9003074085033454960744) (lf 117110136283283)) (node (lf 12282388627) (lf 7822203199355556839452) (lf 12282388627) (lf 12282388627)) (node (lf 16040730823) (lf 1130534357884059662) (lf 16040730823) (lf 16040730823)) (node (lf 140203773452463) (lf 9002803818478277361676) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 828746454143238280) (lf 1008895937332641822) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416639129) (lf 9371765731446508404766) (lf 12416639129) (lf 12416639129)) (node (lf 16577650899) (lf 936839992360697894) (lf 16577650899) (lf 16577650899)) (node (lf 2007225) (lf 8560117993903508357140) (lf 2007225) (lf 2007225)))) (node (node (node (lf 1543577607) (lf 3506487) (lf 6789194543922755797030) (lf 1543577607)) (node (lf 11879637157) (lf 954875276826345539) (lf 11879637157) (lf 11879637157)) (node (lf 11806208975238779568176) (lf 8265105214304626065460) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 17114587351) (lf 1130534362313244752) (lf 17114587351) (lf 17114587351))) (node (node (lf 96217938911367) (lf 3309929) (lf 1153035866164822072) (lf 96217938911367)) (node (lf 8707709976289488437388) (lf 7084369463003828371480) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107132035269) (lf 1130534357481406472) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040927463) (lf 7231952413996934955016) (lf 16040927463) (lf 16040927463))) (node (node (lf 1237015) (lf 734173611149213724) (lf 1237015) (lf 1237015)) (node (lf 134702591025317) (lf 7822284264148849655836) (lf 134702591025317) (lf 134702591025317)) (node (lf 1071978770662473870) (lf 1130531059751780372) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1657385142991847472) (lf 6125057700878335901710) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 1302559) (lf 963864884029186092) (lf 1302559) (lf 1302559)) (node (lf 516147) (lf 9371900839435329765406) (lf 516147) (lf 516147)) (node (lf 15101255833) (lf 891809493645049904) (lf 15101255833) (lf 15101255833)) (node (lf 1720444884026638398) (lf 8707908119275567382548) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 11208417415) (lf 3178821) (lf 1153051258119880742) (lf 11208417415)) (node (lf 12416589961) (lf 1144037459110920259) (lf 12416589961) (lf 12416589961)) (node (lf 1663171) (lf 8265042170506912530496) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 1099008061853302892) (lf 1892581) (lf 1892581))) (node (node (lf 3288440841) (lf 3449251) (lf 8781587035567761784900) (lf 3288440841)) (node (lf 131404458762415) (lf 9371846792941266337816) (lf 131404458762415) (lf 131404458762415)) (node (lf 59928820162629) (lf 1130511268005314572) (lf 59928820162629) (lf 59928820162629)) (node (lf 1925227) (lf 8707754990291166740488) (lf 1925227) (lf 1925227))) (node (node (lf 118207768879239) (lf 918823944650850332) (lf 118207768879239) (lf 118207768879239)) (node (lf 93694038668630720082395158) (lf 9371909845535072895004) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5839167571) (lf 1130517865746268182) (lf 5839167571) (lf 5839167571)) (node (lf 16443547861) (lf 8560081961807954444302) (lf 16443547861) (lf 16443547861))) (node (node (lf 532511) (lf 864790095440904244) (lf 532511) (lf 532511)) (node (lf 1466523) (lf 7896026213243641315372) (lf 1466523) (lf 1466523)) (node (lf 778323) (lf 140754334122032) (lf 778323) (lf 778323)) (node (lf 3350935) (lf 7305739397988488773654) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204363) (lf 3522845) (lf 1153052356557783062) (lf 1204363)) (node (lf 55528894341157) (lf 1008906378532118582) (lf 55528894341157) (lf 55528894341157)) (node (lf 12685058221) (lf 7527091332868290822190) (lf 12685058221) (lf 12685058221)) (node (lf 1810525) (lf 1130531062973005892) (lf 1810525) (lf 1810525))) (node (node (lf 1155085) (lf 3473749) (lf 8781587024572645507120) (lf 1155085)) (node (lf 8633859947400709554314) (lf 7526983234382605828120) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13490512007) (lf 698134917183275016) (lf 13490512007) (lf 13490512007)) (node (lf 7047258149) (lf 6789068426640514777096) (lf 7047258149) (lf 7047258149))) (node (node (lf 29139004465171) (lf 734173610880778264) (lf 8781695128555888640080) (lf 29139004465171)) (node (lf 532529) (lf 9371657643955939688476) (lf 532529) (lf 532529)) (node (lf 121509793800333) (lf 1130500273023090702) (lf 121509793800333) (lf 121509793800333)) (node (lf 1067481769849749676) (lf 6493893502061884063756) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1677893641) (lf 878300893987373086) (lf 1677893641) (lf 1677893641)) (node (lf 35737953542169) (lf 9371729702649489375262) (lf 35737953542169) (lf 35737953542169)) (node (lf 134705007206597) (lf 1130533259848810532) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577896681) (lf 8707538824106122330132) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 9463472261) (lf 3375405) (lf 8560118002699601379364) (lf 9463472261)) (node (lf 10846928735012479320070) (lf 1144019869408149568) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12953575599) (lf 7822239241346715402292) (lf 12953575599) (lf 12953575599)) (node (lf 1008927826794610844) (lf 1130534361642156102) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 918828892453707914) (lf 3440993) (lf 9002893914660080746552) (lf 918828892453707914)) (node (lf 103915728511141) (lf 7379481339386699038744) (lf 103915728511141) (lf 103915728511141)) (node (lf 12101532526851584983048) (lf 882790748243132424) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 9003074085041038983332) (lf 7674584199774221926408) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 99516071190661) (lf 918817891968114712) (lf 9076870070726705397868) (lf 99516071190661)) (node (lf 31339638579237) (lf 7084360458003596869660) (lf 31339638579237) (lf 31339638579237)) (node (lf 16040730767) (lf 140754333843470) (lf 16040730767) (lf 16040730767)) (node (lf 7449976937) (lf 1153022669072302092) (lf 7449976937) (lf 7449976937))) (node (node (lf 1286299) (lf 1144001175226966046) (lf 1286299) (lf 1286299)) (node (lf 106115288703129) (lf 7896071241543333707806) (lf 106115288703129) (lf 106115288703129)) (node (lf 16577650887) (lf 1062940781927301158) (lf 16577650887) (lf 16577650887)) (node (lf 1153056760913526968) (lf 7674728321559367811092) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 2617368583) (lf 3277113) (lf 8560081975002093977638) (lf 2617368583)) (node (lf 12416589991) (lf 1008918473160097859) (lf 12416589991) (lf 12416589991)) (node (lf 869299194305118384) (lf 8265006136212335362102) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 17114587295) (lf 1130538760359821392) (lf 17114587295) (lf 17114587295))) (node (node (lf 783713206178758790) (lf 3375473) (lf 9003074058645175894072) (lf 783713206178758790)) (node (lf 61026184060943) (lf 8264961083723387158552) (lf 61026184060943) (lf 61026184060943)) (node (lf 128106595131529) (lf 1130538755527983112) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577847527) (lf 8707691939896383438856) (lf 16577847527) (lf 16577847527))) (node (node (lf 47830836371475) (lf 878296495806578716) (lf 47830836371475) (lf 47830836371475)) (node (lf 9002857885867424759956) (lf 7527172387765978988572) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5436448841) (lf 1130534358286712852) (lf 5436448841) (lf 5436448841)) (node (lf 16577880275) (lf 7305649321597894688782) (lf 16577880275) (lf 16577880275))) (node (node (lf 855771350710796430) (lf 1144008874291871788) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 417819) (lf 6641611587432091074604) (lf 417819) (lf 417819)) (node (lf 15101239449) (lf 1044931880975925296) (lf 15101239449) (lf 15101239449)) (node (lf 9445881521099734106334) (lf 6493992586751244533782) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1122313) (lf 3162439) (lf 8560118009296671146032) (lf 1122313)) (node (lf 828759099600830600) (lf 6420169582758764707864) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 97926681079912863791333380) (lf 8265060184905422045248) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876131) (lf 1130537662861443182) (lf 1876131) (lf 1876131))) (node (node (lf 5436219405) (lf 3391869) (lf 9076843027138708570180) (lf 5436219405)) (node (lf 7010555477762724118670) (lf 9371864807339775852568) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827939109294114947140) (lf 1130517865075179532) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726091) (lf 8707800026287440527368) (lf 15906726091) (lf 15906726091))) (node (node (lf 100615985488007) (lf 954870333855924252) (lf 100615985488007) (lf 100615985488007)) (node (lf 135802102669491) (lf 6715389548831227346974) (lf 135802102669491) (lf 135802102669491)) (node (lf 14430134419) (lf 1130534358420930582) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 1153018271159943182) (lf 2023543) (lf 2023543))) (node (node (lf 4362313753) (lf 918833285130903604) (lf 4362313753) (lf 4362313753)) (node (lf 2056347) (lf 7822284272944942678060) (lf 2056347) (lf 2056347)) (node (lf 12765570287955020955674) (lf 1130517868027969592) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3547567) (lf 8560172038198548529174) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 548871) (lf 3244303) (lf 8560181045397803286550) (lf 548871)) (node (lf 532505) (lf 1008905279020490804) (lf 532505) (lf 532505)) (node (lf 4362575901) (lf 8265042159511796252716) (lf 4362575901) (lf 4362575901)) (node (lf 1810587) (lf 1130537659237564472) (lf 1810587) (lf 1810587))) (node (node (lf 10268778629) (lf 3375433) (lf 1153022671488221232) (lf 10268778629)) (node (lf 1044936280432214152) (lf 7526974227183351070744) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 8412670172896167502018) (lf 9371954901322555981888) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990891) (lf 140754334679156) (lf 1990891) (lf 1990891))) (node (node (lf 10035389090457404407816) (lf 3539325) (lf 8560226107782356140102) (lf 10035389090457404407816)) (node (lf 8781505959233624260750) (lf 9371954879332323426328) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114897932) (lf 1071941932861472780) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 893029) (lf 9003056017858387312648) (lf 893029) (lf 893029))) (node (node (lf 7896026205551489900690) (lf 1008892084880957468) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 135801968320663) (lf 7895981169550786134046) (lf 135801968320663) (lf 135801968320663)) (node (lf 12544200348022960848916) (lf 792723704772952100) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 13798700558169410289718) (lf 1153035863346249742) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 7158066364012550996100) (lf 3178789) (lf 7674593222366639472676) (lf 7158066364012550996100)) (node (lf 11611185285) (lf 918839888039215168) (lf 11611185285) (lf 11611185285)) (node (lf 4362592311) (lf 7822284274044454305838) (lf 4362592311) (lf 4362592311)) (node (lf 761941) (lf 1130537660042870852) (lf 761941) (lf 761941))) (node (node (lf 42334217805837) (lf 3473751) (lf 8781713125362212110384) (lf 42334217805837)) (node (lf 59926672416805) (lf 6420241640352802766872) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535120453701) (lf 698140414741495816) (lf 44535120453701) (lf 44535120453701)) (node (lf 6778560549) (lf 8707529810309797806088) (lf 6778560549) (lf 6778560549))) (node (node (lf 29139004465157) (lf 878296495538143256) (lf 9003074071839315427408) (lf 29139004465157)) (node (lf 105564995961004) (lf 7527046286976412385308) (lf 105564995961004) (lf 105564995961004)) (node (lf 8707854109071898132620) (lf 936833944174329870) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735143) (lf 6493992581253686394892) (lf 8523735143) (lf 8523735143))) (node (node (lf 101715094462613) (lf 878307491057238046) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288719541) (lf 8264952079822667284510) (lf 106115288719541) (lf 106115288719541)) (node (lf 65426780905495) (lf 140754334023716) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249001657) (lf 7231916391796985692180) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 11074117765) (lf 3440943) (lf 8781587017975575740452) (lf 11074117765)) (node (lf 11745419399) (lf 954873077803057219) (lf 11745419399) (lf 11745419399)) (node (lf 17114325175) (lf 7822284277342989189172) (lf 17114325175) (lf 17114325175)) (node (lf 8523604055) (lf 140750777180230) (lf 8523604055) (lf 8523604055))) (node (node (lf 2080497671) (lf 3195235) (lf 8707755016679445807160) (lf 2080497671)) (node (lf 130304007577741) (lf 9371729699350954491928) (lf 130304007577741) (lf 130304007577741)) (node (lf 110514274869385) (lf 936833943771676680) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274535) (lf 1153012773199069192) (lf 7047274535) (lf 7047274535))) (node (node (lf 117110136283269) (lf 963853888912908312) (lf 117110136283269) (lf 117110136283269)) (node (lf 64325255864357) (lf 7084369465202851627036) (lf 64325255864357) (lf 64325255864357)) (node (lf 14966907023) (lf 792718756500865044) (lf 14966907023) (lf 14966907023)) (node (lf 7449747505) (lf 1153035863212032012) (lf 7449747505) (lf 7449747505))) (node (node (lf 1946329101) (lf 819749701120606252) (lf 1946329101) (lf 1946329101)) (node (lf 12953526425) (lf 7896107270340352737310) (lf 12953526425) (lf 12953526425)) (node (lf 135804116066455) (lf 1130538757541249062) (lf 135804116066455) (lf 135804116066455)) (node (lf 208914994790460) (lf 8560181044298291658772) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 9597689991) (lf 3522875) (lf 1153030367398641702) (lf 9597689991)) (node (lf 15637733513) (lf 1008922877850550356) (lf 15637733513) (lf 15637733513)) (node (lf 1153027620096901296) (lf 8265060179407863906358) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15101305041) (lf 1130537662458789992) (lf 15101305041) (lf 15101305041))) (node (node (lf 122889) (lf 3277173) (lf 7674737355146901635140) (lf 122889)) (node (lf 91277957943850287122169894) (lf 7896071238244798824472) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1663051) (lf 738675560435449868) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 8560172030501967134728) (lf 15503777959) (lf 15503777959))) (node (node (lf 84023517546408279848181766) (lf 819740898585133084) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 31339772796967) (lf 7822338307344378200092) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510223433) (lf 1130494776001740822) (lf 6510223433) (lf 6510223433)) (node (lf 7852679253) (lf 9076536752677232869390) (lf 7852679253) (lf 7852679253))) (node (node (lf 2080612377) (lf 878307492130979886) (lf 2080612377) (lf 2080612377)) (node (lf 1548443) (lf 7084360466799689891884) (lf 1548443) (lf 1548443)) (node (lf 15101141145) (lf 1071953478740197424) (lf 15101141145) (lf 15101141145)) (node (lf 17249067201) (lf 7305658333195195957270) (lf 17249067201) (lf 17249067201))))) (node (node (node (node (lf 1204357) (lf 3277079) (lf 8781587010278994346006) (lf 1204357)) (node (lf 319523) (lf 864791188510081078) (lf 319523) (lf 319523)) (node (lf 499765) (lf 8265105209906579554348) (lf 499765) (lf 499765)) (node (lf 1826971) (lf 891820483057057819) (lf 1826971) (lf 1826971))) (node (node (lf 1006739467) (lf 3391821) (lf 1153029268558086192) (lf 1006739467)) (node (lf 3154468875) (lf 9371648634557661675544) (lf 3154468875) (lf 3154468875)) (node (lf 8412670172895966150788) (lf 9371954905720602493000) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990819) (lf 7674476113383164837896) (lf 1990819) (lf 1990819))) (node (node (lf 10134659219) (lf 3441023) (lf 8707908146763358076998) (lf 10134659219)) (node (lf 3288719405) (lf 6715326497336932417564) (lf 3288719405) (lf 3288719405)) (node (lf 112713566560397) (lf 1130538755796418572) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315497005) (lf 9003074032256896827400) (lf 7315497005) (lf 7315497005))) (node (node (lf 1253401) (lf 1144021518205829148) (lf 1253401) (lf 1253401)) (node (lf 9076626847213796245654) (lf 6715398556030482104350) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704470319301) (lf 1130511269615927332) (lf 134704470319301) (lf 134704470319301)) (node (lf 17114783959) (lf 1153052356020912142) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 2483101701) (lf 3326245) (lf 7674638258362913259556) (lf 2483101701)) (node (lf 15369281669) (lf 954868679756505152) (lf 15369281669) (lf 15369281669)) (node (lf 4228309039) (lf 8265042160611307880494) (lf 4228309039) (lf 4228309039)) (node (lf 761885) (lf 140754334285892) (lf 761885) (lf 761885))) (node (node (lf 95118293049477) (lf 3391835) (lf 1153052358302613552) (lf 95118293049477)) (node (lf 90673421238059478307651620) (lf 7527046284777389129752) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535120453641) (lf 747682759421771784) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638241445) (lf 7231799291609604079624) (lf 15638241445) (lf 15638241445))) (node (node (lf 99516071190675) (lf 810731500307120152) (lf 1153055658985029712) (lf 99516071190675)) (node (lf 12282405043) (lf 6641611578635998052380) (lf 12282405043) (lf 12282405043)) (node (lf 16040730827) (lf 1062934733740933134) (lf 16040730827) (lf 16040730827)) (node (lf 140203773485231) (lf 7674638245168773726220) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10268876937) (lf 954870333990141982) (lf 10268876937) (lf 10268876937)) (node (lf 12953526455) (lf 7527091324072197799966) (lf 12953526455) (lf 12953526455)) (node (lf 12618104419007622332438) (lf 882796796832153638) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2105589) (lf 7231952420594004721684) (lf 2105589) (lf 2105589)))) (node (node (node (lf 13221798021) (lf 3359031) (lf 8707908128071660404772) (lf 13221798021)) (node (lf 100617059360903) (lf 1008916280780783688) (lf 100617059360903) (lf 100617059360903)) (node (lf 1581121) (lf 7822338320538517733428) (lf 1581121) (lf 1581121)) (node (lf 17114603743) (lf 1062963871671484496) (lf 17114603743) (lf 17114603743))) (node (node (lf 96217938911371) (lf 3178857) (lf 8707800052675719594040) (lf 96217938911371)) (node (lf 8707655931444491223180) (lf 7527082313574408159256) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13490512009) (lf 1062934733338279944) (lf 13490512009) (lf 13490512009)) (node (lf 7986798663) (lf 8781442887394336833544) (lf 7986798663) (lf 7986798663))) (node (node (lf 7822230218758660702340) (lf 1144003925751349272) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93091568025198314593222676) (lf 8264961085922410414108) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1071971074081079438) (lf 1130512368053829652) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 7047094321) (lf 6051198666989325418510) (lf 7047094321) (lf 7047094321))) (node (node (lf 990895282651873428) (lf 900827139401121836) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 516157) (lf 8265060166213724373022) (lf 516157) (lf 516157)) (node (lf 1761493) (lf 1130504673351368752) (lf 1761493) (lf 1761493)) (node (lf 2089087) (lf 8707800032884510294036) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10134610055) (lf 3473729) (lf 1153035864956862502) (lf 10134610055)) (node (lf 12416491657) (lf 1144031961552699459) (lf 12416491657) (lf 12416491657)) (node (lf 680003) (lf 9371954895824997842998) (lf 680003) (lf 680003)) (node (lf 942181) (lf 1071986461069115419) (lf 942181) (lf 942181))) (node (node (lf 663567) (lf 3252619) (lf 1153030369411907652) (lf 663567)) (node (lf 97318524510375) (lf 7822320290746845429784) (lf 97318524510375) (lf 97318524510375)) (node (lf 1663115) (lf 1130500272888872972) (lf 1663115) (lf 1663115)) (node (lf 1908967) (lf 1153029265873731592) (lf 1908967) (lf 1908967))) (node (node (lf 100615985504407) (lf 878307490923020316) (lf 100615985504407) (lf 100615985504407)) (node (lf 30239992635415) (lf 8265096193911231774748) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101206733) (lf 1130511268676403222) (lf 15101206733) (lf 15101206733)) (node (lf 13724904574675183108148) (lf 7231916388498450808846) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 253977) (lf 1008901984982138926) (lf 253977) (lf 253977)) (node (lf 1564827) (lf 8264952087519248678956) (lf 1564827) (lf 1564827)) (node (lf 778333) (lf 1130538758212337712) (lf 778333) (lf 778333)) (node (lf 3187075) (lf 9076590800270807924758) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204359) (lf 3391773) (lf 1153049058022850582) (lf 1204359)) (node (lf 1466531) (lf 954863182198366262) (lf 1466531) (lf 1466531)) (node (lf 12953559221) (lf 8264952088618760306734) (lf 12953559221) (lf 12953559221)) (node (lf 2056395) (lf 936856485035114564) (lf 2056395) (lf 2056395))) (node (node (lf 11476787339) (lf 3375445) (lf 1153030368069730352) (lf 11476787339)) (node (lf 15772000427) (lf 6715326495137909162008) (lf 15772000427) (lf 15772000427)) (node (lf 98531217821732469624815622) (lf 9371954907919625748556) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315726437) (lf 8707502788712033533960) (lf 7315726437) (lf 7315726437))) (node (node (lf 14161207443) (lf 734172511369134104) (lf 1153051260267364422) (lf 14161207443)) (node (lf 4362477613) (lf 7822131141761518780444) (lf 4362477613) (lf 4362477613)) (node (lf 130306960662733) (lf 747682759824424974) (lf 130306960662733) (lf 130306960662733)) (node (lf 130307833233580) (lf 1153055654153191432) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1677910025) (lf 878297595452440606) (lf 1677910025) (lf 1677910025)) (node (lf 35737953558581) (lf 7822203200455068467230) (lf 35737953558581) (lf 35737953558581)) (node (lf 16443416773) (lf 1130517866685792292) (lf 16443416773) (lf 16443416773)) (node (lf 16577650871) (lf 7305586274501646270484) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 2483200005) (lf 3260711) (lf 1153018272636338212) (lf 2483200005)) (node (lf 1368103) (lf 1008911880586788928) (lf 1368103) (lf 1368103)) (node (lf 8523341871) (lf 8265105211006091182126) (lf 8523341871) (lf 8523341871)) (node (lf 14832804045) (lf 1130531063107223622) (lf 14832804045) (lf 14832804045))) (node (node (lf 774704907278172292) (lf 3318163) (lf 7674728341350577111096) (lf 774704907278172292)) (node (lf 97318390292645) (lf 6641611576436974796824) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729259970569) (lf 828747552714588168) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 8707538817509052563464) (lf 16443547845) (lf 16443547845))) (node (node (lf 86321931657349) (lf 878307490654584856) (lf 9076861061328427384936) (lf 86321931657349)) (node (lf 16308953267) (lf 7895990175650529263644) (lf 16308953267) (lf 16308953267)) (node (lf 14027382927) (lf 1130537656418992142) (lf 14027382927) (lf 14027382927)) (node (lf 16040911023) (lf 1153018271025725452) (lf 16040911023) (lf 16040911023))) (node (node (lf 237595) (lf 1008893184392585246) (lf 237595) (lf 237595)) (node (lf 1515703) (lf 7379562407478526738462) (lf 1515703) (lf 1515703)) (node (lf 14430134423) (lf 1130517866820010022) (lf 14430134423) (lf 14430134423)) (node (lf 2105577) (lf 8707691946493453205524) (lf 2105577) (lf 2105577)))) (node (node (node (lf 2617319431) (lf 3522871) (lf 7231916401692590342182) (lf 2617319431)) (node (lf 12416508069) (lf 963882476215304259) (lf 12416508069) (lf 12416508069)) (node (lf 141300197744817) (lf 9371954894725486215220) (lf 141300197744817) (lf 141300197744817)) (node (lf 14967038111) (lf 1098992668690514000) (lf 14967038111) (lf 14967038111))) (node (node (lf 10671480967) (lf 3342697) (lf 8707908139066776682552) (lf 10671480967)) (node (lf 1433647) (lf 7379517368183718068248) (lf 1433647) (lf 1433647)) (node (lf 114912455598217) (lf 1098963530357309448) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577798375) (lf 7305739390291907379208) (lf 16577798375) (lf 16577798375))) (node (node (lf 30238650343447) (lf 711654507528044572) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702322458773) (lf 7896071240443822080028) (lf 134702322458773) (lf 134702322458773)) (node (lf 1712209) (lf 1062934734143586324) (lf 1712209) (lf 1712209)) (node (lf 1657384043480219696) (lf 6493992582353198022670) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 2080563215) (lf 1008900885470511148) (lf 2080563215) (lf 2080563215)) (node (lf 516139) (lf 8265105202209998159902) (lf 516139) (lf 516139)) (node (lf 1761481) (lf 1130512369932877872) (lf 1761481) (lf 1761481)) (node (lf 14093884494345342271550) (lf 9003074038853966594068) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 13355901063) (lf 3195205) (lf 1153052357631524902) (lf 13355901063)) (node (lf 15637881009) (lf 1144037463741677664) (lf 15637881009) (lf 15637881009)) (node (lf 1728707) (lf 9371846814931498893376) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 1130537662727225452) (lf 1925349) (lf 1925349))) (node (node (lf 5435924489) (lf 3187075) (lf 9076734940747651481668) (lf 5435924489)) (node (lf 131403519221903) (lf 7822338305145354944536) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535388872717) (lf 891797947766325260) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976939) (lf 9076689871766028861448) (lf 7449976939) (lf 7449976939))) (node (node (lf 118209782161559) (lf 918820090991370268) (lf 118209782161559) (lf 118209782161559)) (node (lf 93696104730989123407855654) (lf 9371954881531346681884) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430150867) (lf 1130531059885998102) (lf 14430150867) (lf 14430150867)) (node (lf 16443547829) (lf 8707655914397899292686) (lf 16443547829) (lf 16443547829))) (node (node (lf 794655) (lf 864790088998453300) (lf 794655) (lf 794655)) (node (lf 2056371) (lf 8264961094718503436332) (lf 2056371) (lf 2056371)) (node (lf 778315) (lf 1130511270958104632) (lf 778315) (lf 778315)) (node (lf 3449251) (lf 7674674279463350894614) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335435) (lf 3359007) (lf 1153056754604359702) (lf 1335435)) (node (lf 10773348927599370608674) (lf 1008913531129298998) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12685058205) (lf 7896026214343152943150) (lf 12685058205) (lf 12685058205)) (node (lf 6510321749) (lf 1062957274601717828) (lf 6510321749) (lf 6510321749))) (node (node (lf 3020005387) (lf 3539285) (lf 1153035865627951152) (lf 3020005387)) (node (lf 1417261) (lf 7822131139562495524888) (lf 1417261) (lf 1417261)) (node (lf 15503909063) (lf 698136016694919176) (lf 15503909063) (lf 15503909063)) (node (lf 7315693637) (lf 7231790284410349322248) (lf 7315693637) (lf 7315693637))) (node (node (lf 46732801122323) (lf 711652308504789016) (lf 9003056057440805912656) (lf 46732801122323)) (node (lf 11879702701) (lf 6420241642551826022428) (lf 11879702701) (lf 11879702701)) (node (lf 130305886822541) (lf 1130504671069667342) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307430383788) (lf 7674485122781442850828) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 3825410069) (lf 819744752982736926) (lf 3825410069) (lf 3825410069)) (node (lf 1405158271937331252) (lf 6715425577628246376478) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 121510330671253) (lf 1071946881670430756) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023669) (lf 1153003977911222292) (lf 2023669) (lf 2023669)))) (node (node (node (lf 10000343173) (lf 3391789) (lf 7674728330355460833316) (lf 10000343173)) (node (lf 10847144912193109418018) (lf 1144019866924638272) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12953575583) (lf 7896026217641687826484) (lf 12953575583) (lf 12953575583)) (node (lf 1826911) (lf 1130537660177088582) (lf 1826911) (lf 1826911))) (node (node (lf 7527046286980775231620) (lf 3473761) (lf 9076680890955053170744) (lf 7527046286980775231620)) (node (lf 97318390243469) (lf 7527055291976643887128) (lf 97318390243469) (lf 97318390243469)) (node (lf 12101532530700077006856) (lf 1130511267736879112) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1892455) (lf 8707601867903835865096) (lf 1892455) (lf 1892455))) (node (node (lf 117110136316053) (lf 918841536568459288) (lf 1153052362329145452) (lf 117110136316053)) (node (lf 31339638579221) (lf 7379508363183486566428) (lf 31339638579221) (lf 31339638579221)) (node (lf 16040681671) (lf 698140415546802196) (lf 16040681671) (lf 16040681671)) (node (lf 7449976913) (lf 9076680866765797359628) (lf 7449976913) (lf 7449976913))) (node (node (lf 1302683) (lf 1144021518340046878) (lf 1302683) (lf 1302683)) (node (lf 12953526453) (lf 8265006123018195828766) (lf 12953526453) (lf 12953526453)) (node (lf 14430036119) (lf 1130533259983028262) (lf 14430036119) (lf 14430036119)) (node (lf 2089211) (lf 8560172037099036901396) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4764852231) (lf 3309881) (lf 8781442903887011250214) (lf 4764852231)) (node (lf 11879637129) (lf 1008918479804039244) (lf 11879637129) (lf 11879637129)) (node (lf 9445602264933595545776) (lf 7896107283534492270646) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1843297) (lf 140754334384208) (lf 1843297) (lf 1843297))) (node (node (lf 1006739465) (lf 3408241) (lf 9076861034940148318264) (lf 1006739465)) (node (lf 25841409253391) (lf 9371765728147973521432) (lf 25841409253391) (lf 25841409253391)) (node (lf 15638077641) (lf 140747891343368) (lf 15638077641) (lf 15638077641)) (node (lf 16040911047) (lf 9002839845076273135624) (lf 16040911047) (lf 16040911047))) (node (node (lf 47830836371463) (lf 783715955829489692) (lf 47830836371463) (lf 47830836371463)) (node (lf 9002839869819446395028) (lf 7822320292945868685340) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510223437) (lf 1130537656821645332) (lf 6510223437) (lf 6510223437)) (node (lf 16577880243) (lf 7674584203072756809742) (lf 16577880243) (lf 16577880243))) (node (node (lf 999886538786652302) (lf 1144008871808360492) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11584834534455200006170) (lf 7084333445201925619756) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1745097) (lf 1130531061630828592) (lf 1745097) (lf 1745097)) (node (lf 9445881521099733975230) (lf 7305649325995941199894) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4899151881) (lf 3211591) (lf 8707691961886615994416) (lf 4899151881)) (node (lf 1044936280432230564) (lf 6641530511643681980440) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 97926681115941660810297348) (lf 9371864829330008408128) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925351) (lf 1130538762373087342) (lf 1925351) (lf 1925351))) (node (node (lf 401417) (lf 3416479) (lf 1153049061109858372) (lf 401417)) (node (lf 8781505959783715651750) (lf 8265096191712208519192) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344237589254090412032012) (lf 1044920335097200652) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726059) (lf 9002947931467330224136) (lf 15906726059) (lf 15906726059))) (node (node (lf 118208171532423) (lf 963856087936163868) (lf 118208171532423) (lf 118208171532423)) (node (lf 135802505339063) (lf 7084324430306089467934) (lf 135802505339063) (lf 135802505339063)) (node (lf 8929188018558074372242) (lf 1130537656955863062) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826975260759) (lf 1153022669206519822) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 6509797401) (lf 954862082686738484) (lf 6509797401) (lf 6509797401)) (node (lf 9224227824150015983770) (lf 7896071249239915102252) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827037) (lf 1130531062167699512) (lf 1827037) (lf 1827037)) (node (lf 3178761) (lf 8707745990788493377558) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457297) (lf 1153030366324899862) (lf 77978150488493595035746308)) (node (lf 794649) (lf 1008913530995081268) (lf 794649) (lf 794649)) (node (lf 532541) (lf 8265060173910305767468) (lf 532541) (lf 532541)) (node (lf 1827027) (lf 1130538758749208632) (lf 1827027) (lf 1827027))) (node (node (lf 13490004101) (lf 3424585) (lf 7674728336952530599984) (lf 13490004101)) (node (lf 1400875) (lf 7822122132363240767512) (lf 1400875) (lf 1400875)) (node (lf 7822338331541218279556) (lf 8265060189303468556360) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925315) (lf 140754334695542) (lf 1925315) (lf 1925315))) (node (node (lf 1204243) (lf 3359103) (lf 8707800060372300988486) (lf 1204243)) (node (lf 1450033) (lf 6346391615862070296604) (lf 1450033) (lf 1450033)) (node (lf 114912724082885) (lf 1130534357749841932) (lf 114912724082885) (lf 114912724082885)) (node (lf 893005) (lf 9076842994153359736840) (lf 893005) (lf 893005))) (node (node (lf 7896026202252887867526) (lf 1008913529384468508) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 7010591510958326464662) (lf 8264916051025648255006) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12544308438262509879316) (lf 1130500274499485732) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 17114783987) (lf 8707908115977032499214) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1089541) (lf 3195173) (lf 6789194542823244169252) (lf 1089541)) (node (lf 15369347237) (lf 918839882200670272) (lf 15369347237) (lf 15369347237)) (node (lf 4362592303) (lf 7896071250339426730030) (lf 4362592303) (lf 4362592303)) (node (lf 6241820701) (lf 1107993268392067099) (lf 6241820701) (lf 6241820701))) (node (node (lf 95118293049483) (lf 3490135) (lf 9003074054247129382960) (lf 95118293049483)) (node (lf 59926672416781) (lf 6715389545532692463640) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729259987013) (lf 1130485978969063432) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906709733) (lf 1153002877594271752) (lf 15906709733) (lf 15906709733))) (node (node (lf 46732801187861) (lf 783715955561054232) (lf 9076861048134287851600) (lf 46732801187861)) (node (lf 1466419) (lf 7822194192156302082076) (lf 1466419) (lf 1466419)) (node (lf 8707854107422429315212) (lf 1130517865209397262) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449927727) (lf 7674584201973245181964) (lf 7449927727) (lf 7449927727))) (node (node (lf 10268893333) (lf 918821190502998046) (lf 10268893333) (lf 10268893333)) (node (lf 12416639157) (lf 9371756724247253647390) (lf 12416639157) (lf 12416639157)) (node (lf 12618104422856248672326) (lf 792724804284579878) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2023657) (lf 8707655917696434176020) (lf 2023657) (lf 2023657)))) (node (node (node (lf 13221601413) (lf 3457327) (lf 9002947946860493013028) (lf 13221601413)) (node (lf 12282290311) (lf 963880277192015939) (lf 12282290311) (lf 12282290311)) (node (lf 12819226783) (lf 7896071253637961613364) (lf 12819226783) (lf 12819226783)) (node (lf 6376054815) (lf 140754334302278) (lf 6376054815) (lf 6376054815))) (node (node (lf 3154239495) (lf 3260771) (lf 9002902921859335503928) (lf 3154239495)) (node (lf 130303739076749) (lf 6715425574329711493144) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027399367) (lf 1130517864806744072) (lf 14027399367) (lf 14027399367)) (node (lf 7986864231) (lf 7231916385199915925512) (lf 7986864231) (lf 7986864231))) (node (node (lf 6641530511650192507012) (lf 1008895936929988632) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 64325255864341) (lf 7379517370382741323804) (lf 64325255864341) (lf 64325255864341)) (node (lf 16040648847) (lf 1130500273425743892) (lf 16040648847) (lf 16040648847)) (node (lf 7315726417) (lf 8781713105571002810380) (lf 7315726417) (lf 7315726417))) (node (node (lf 85837127663780156267462668) (lf 864785697394393132) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1581241) (lf 8265042151815214858270) (lf 1581241) (lf 1581241)) (node (lf 9076798001593970114710) (lf 140754334040102) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 208914994659388) (lf 8707754996888236507156) (lf 208914994659388) (lf 208914994659388)))) (node (node (node (lf 10134560903) (lf 3350935) (lf 8560226090190170095654) (lf 10134560903)) (node (lf 12416589989) (lf 1144030862041055299) (lf 12416589989) (lf 12416589989)) (node (lf 565315) (lf 9371864823832450269238) (lf 565315) (lf 565315)) (node (lf 17248821469) (lf 1130538761970434152) (lf 17248821469) (lf 17248821469))) (node (node (lf 3288457225) (lf 3309941) (lf 8560181070686570725444) (lf 3288457225)) (node (lf 91277957880799342247591950) (lf 8265006119719660945432) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1679563) (lf 747682759690207244) (lf 1679563) (lf 1679563)) (node (lf 9076870068535266164902) (lf 8707745983091911983112) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 87421443301523) (lf 878301993364799516) (lf 87421443301523) (lf 87421443301523)) (node (lf 31339772698647) (lf 7896125283639350624284) (lf 31339772698647) (lf 31339772698647)) (node (lf 663625) (lf 792718756635082774) (lf 663625) (lf 663625)) (node (lf 7852679221) (lf 1153011674090078222) (lf 7852679221) (lf 7852679221))) (node (node (lf 253981) (lf 900827139535339566) (lf 253981) (lf 253981)) (node (lf 2056381) (lf 7379508371979579588652) (lf 2056381) (lf 2056381)) (node (lf 1843353) (lf 1130534360165761072) (lf 1843353) (lf 1843353)) (node (lf 141304358772929) (lf 6789194535126662774806) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1335429) (lf 3293463) (lf 9076734915458884042774) (lf 1335429)) (node (lf 1351843) (lf 878307492667850806) (lf 1351843) (lf 1351843)) (node (lf 4094009373) (lf 9371954890327439704108) (lf 4094009373) (lf 4094009373)) (node (lf 1728715) (lf 891820488761327684) (lf 1728715) (lf 1728715))) (node (node (lf 9597722763) (lf 3440973) (lf 7674737344151785357360) (lf 9597722763)) (node (lf 7181033515) (lf 6346391613663047041048) (lf 7181033515) (lf 7181033515)) (node (lf 1630279) (lf 8265096220299510841420) (lf 1630279) (lf 1630279)) (node (lf 1597603) (lf 8559919828922833928200) (lf 1597603) (lf 1597603))) (node (node (lf 12013707411) (lf 3473791) (lf 9076843028238220197958) (lf 12013707411)) (node (lf 4362477615) (lf 7084261378811794538524) (lf 4362477615) (lf 4362477615)) (node (lf 121510062301381) (lf 140747891376140) (lf 121510062301381) (lf 121510062301381)) (node (lf 130307900154029) (lf 9076861008551869251592) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1677910037) (lf 774708756708950046) (lf 1677910037) (lf 1677910037)) (node (lf 9076653869361651826838) (lf 7084333437505344225310) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 117112149942421) (lf 891802896575283236) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783927) (lf 6493929535256949604372) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 4630585349) (lf 3162407) (lf 8560081973902582349860) (lf 4630585349)) (node (lf 99517413499013) (lf 954870336271843392) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228309023) (lf 8265060175009817395246) (lf 4228309023) (lf 4228309023)) (node (lf 15101305045) (lf 936857584546742342) (lf 15101305045) (lf 15101305045))) (node (node (lf 112710479093893) (lf 3440987) (lf 1153055656837546032) (lf 112710479093893)) (node (lf 90673421184014633310388236) (lf 7895981166252251250712) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57729259986953) (lf 1130494775062216712) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443613413) (lf 7305586267904576503816) (lf 16443613413) (lf 16443613413))) (node (node (lf 99516339626131) (lf 819738699561877528) (lf 1153056758496673872) (lf 99516339626131)) (node (lf 12148170899) (lf 7084333436405832597532) (lf 12148170899) (lf 12148170899)) (node (lf 14027415695) (lf 1130533258372415502) (lf 14027415695) (lf 14027415695)) (node (lf 16040943791) (lf 8707655913298387664908) (lf 16040943791) (lf 16040943791))) (node (node (lf 12416393365) (lf 963857187447791646) (lf 12416393365) (lf 12416393365)) (node (lf 106115288719513) (lf 7822239229252087496734) (lf 106115288719513) (lf 106115288719513)) (node (lf 103367511432038389123694614) (lf 1130511269750145062) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17248985273) (lf 7305739396888977145876) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 1105927) (lf 3408183) (lf 9076861023945032040484) (lf 1105927)) (node (lf 127005875364007) (lf 1144024264971190339) (lf 127005875364007) (lf 127005875364007)) (node (lf 4362575929) (lf 8265060178308352278580) (lf 4362575929) (lf 4362575929)) (node (lf 15101321375) (lf 1130533262801600592) (lf 15101321375) (lf 15101321375))) (node (node (lf 10671480971) (lf 3211625) (lf 8781587028970692018232) (lf 10671480971)) (node (lf 8707709976289488486540) (lf 8264952076524132401176) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128106595147913) (lf 1130533257969762312) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986798631) (lf 9002803816279254106120) (lf 7986798631) (lf 7986798631))) (node (node (lf 7822230220957683957892) (lf 1143997876692082712) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101716973740181) (lf 7379562406379015110684) (lf 101716973740181) (lf 101716973740181)) (node (lf 1071978771065159822) (lf 936833944576983060) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1657385143260479536) (lf 6051207674188580175886) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 990895282651873420) (lf 918828892922937388) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 499755) (lf 9371864810638310735902) (lf 499755) (lf 499755)) (node (lf 14430150809) (lf 882802294390292528) (lf 14430150809) (lf 14430150809)) (node (lf 1720444884563640382) (lf 9002947938064399990804) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 11208351879) (lf 3522881) (lf 8707908129171172032550) (lf 11208351879)) (node (lf 15637880997) (lf 1144031966183538774) (lf 15637880997) (lf 15637880997)) (node (lf 1614019) (lf 7527172407557188288576) (lf 1614019) (lf 1614019)) (node (lf 942183) (lf 1071986464089030764) (lf 942183) (lf 942183))) (node (node (lf 5436219407) (lf 3277175) (lf 8560226106682844512324) (lf 5436219407)) (node (lf 97318524477583) (lf 7896107267041817853976) (lf 97318524477583) (lf 97318524477583)) (node (lf 1679437) (lf 1130504670935449612) (lf 1679437) (lf 1679437)) (node (lf 1908965) (lf 7674737322161552801800) (lf 1908965) (lf 1908965))) (node (node (lf 118208171548823) (lf 900805692213452828) (lf 118208171548823) (lf 118208171548823)) (node (lf 65424633258023) (lf 9371900838335818137628) (lf 65424633258023) (lf 65424633258023)) (node (lf 15101206729) (lf 1130512368188047382) (lf 15101206729) (lf 15101206729)) (node (lf 16443662549) (lf 7305703364793423233038) (lf 16443662549) (lf 16443662549))) (node (node (lf 4362330137) (lf 1008913530592428078) (lf 4362330137) (lf 4362330137)) (node (lf 2056383) (lf 7084369473998944649260) (lf 2056383) (lf 2056383)) (node (lf 761931) (lf 140749299908635) (lf 761931) (lf 761931)) (node (lf 3293443) (lf 1153018271696814102) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1335431) (lf 3473693) (lf 9076861016248450646038) (lf 1335431)) (node (lf 1351717) (lf 963877534855512118) (lf 1351717) (lf 1351717)) (node (lf 12953559213) (lf 7084369475098456277038) (lf 12953559213) (lf 12953559213)) (node (lf 1663131) (lf 1130517868833275972) (lf 1663131) (lf 1663131))) (node (node (lf 13624270987) (lf 3391829) (lf 8560226095687728234544) (lf 13624270987)) (node (lf 11745452171) (lf 7084261376612771282968) (lf 11745452171) (lf 11745452171)) (node (lf 12027736550504384708614) (lf 9371954912317672259668) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852597349) (lf 1152999579059339272) (lf 7852597349) (lf 7852597349))) (node (node (lf 7748434236364146507923) (lf 702645109250031640) (lf 1153052359779008582) (lf 7748434236364146507923)) (node (lf 4362477613) (lf 7895918118056491204636) (lf 4362477613) (lf 4362477613)) (node (lf 130306155323533) (lf 1130494775464869902) (lf 130306155323533) (lf 130306155323533)) (node (lf 1067481769849749676) (lf 1153056753664835592) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 3825410071) (lf 810737553727979550) (lf 3825410071) (lf 3825410071)) (node (lf 31339772813337) (lf 7895990176750040891422) (lf 31339772813337) (lf 31339772813337)) (node (lf 14295802005) (lf 1130531060825522212) (lf 14295802005) (lf 14295802005)) (node (lf 9372058511608756486326) (lf 7674521155976508391444) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 4630683653) (lf 3309863) (lf 7305739405685070168100) (lf 4630683653)) (node (lf 30239724199943) (lf 1008911876090257472) (lf 30239724199943) (lf 30239724199943)) (node (lf 8523341855) (lf 9371954891426951331886) (lf 8523341855) (lf 8523341855)) (node (lf 14832803997) (lf 1062958374113345606) (lf 14832803997) (lf 14832803997))) (node (node (lf 918820095354028164) (lf 3375457) (lf 8560172056890246201400) (lf 918820095354028164)) (node (lf 97318390292621) (lf 6715398552731947221016) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729796874249) (lf 1130504670667014152) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547813) (lf 1153003977105915912) (lf 16443547813) (lf 16443547813))) (node (node (lf 99516339658901) (lf 900827138058944536) (lf 1153051262549065832) (lf 99516339658901)) (node (lf 8929043885775664726162) (lf 8264925057125391384604) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16040845521) (lf 1130538755930636302) (lf 16040845521) (lf 16040845521)) (node (lf 17114718383) (lf 7674674273965792755724) (lf 17114718383) (lf 17114718383))) (node (node (lf 253979) (lf 1008913529518686238) (lf 253979) (lf 253979)) (node (lf 12416639129) (lf 7527136360068471586846) (lf 12416639129) (lf 12416639129)) (node (lf 14967038151) (lf 1044926383417786406) (lf 14967038151) (lf 14967038151)) (node (lf 2105529) (lf 1153022669609173012) (lf 2105529) (lf 2105529)))) (node (node (node (lf 4764803079) (lf 3178809) (lf 7305703377987562766374) (lf 4764803079)) (node (lf 11208532105) (lf 963882483530252364) (lf 11208532105) (lf 11208532105)) (node (lf 141300197728433) (lf 7379562420672666271798) (lf 141300197728433) (lf 141300197728433)) (node (lf 2089183) (lf 1130537660848177232) (lf 2089183) (lf 2089183))) (node (node (lf 11745222791) (lf 3457387) (lf 8781695115361749106744) (lf 11745222791)) (node (lf 26941189316623) (lf 7527091320773662916632) (lf 26941189316623) (lf 26941189316623)) (node (lf 15638012101) (lf 1130537656016338952) (lf 15638012101) (lf 15638012101)) (node (lf 15638257863) (lf 7674674271766769500168) (lf 15638257863) (lf 15638257863))) (node (node (lf 47830836387863) (lf 878288799225069596) (lf 47830836387863) (lf 47830836387863)) (node (lf 6936804533563976614036) (lf 8265006121918684200988) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53331750395977) (lf 1130533258775068692) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986913395) (lf 6789140487533087719438) (lf 7986913395) (lf 7986913395))) (node (node (lf 86441664369572064459407374) (lf 1008900880973979692) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 516123) (lf 9371909846634584522782) (lf 516123) (lf 516123)) (node (lf 1761433) (lf 936845489918836784) (lf 1761433) (lf 1761433)) (node (lf 141304358887647) (lf 9076861015148939018260) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 13356032135) (lf 3293509) (lf 7305739412282139934768) (lf 13356032135)) (node (lf 15637815433) (lf 5829873772398985314328) (lf 15637815433) (lf 15637815433)) (node (lf 1613893) (lf 7822338327135587500096) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 1108015261108060268) (lf 1990885) (lf 1990885))) (node (node (lf 401421) (lf 3219847) (lf 1153035866970128452) (lf 401421)) (node (lf 131403384971407) (lf 7896125281440327368728) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928820162573) (lf 1130512367516958732) (lf 59928820162573) (lf 59928820162573)) (node (lf 13355938164705535279146) (lf 1153030365385375752) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 100615985488019) (lf 918841536836894748) (lf 100615985488019) (lf 100615985488019)) (node (lf 93696104730989123407855638) (lf 6420241643651337650206) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14295916691) (lf 1062934734277804054) (lf 14295916691) (lf 14295916691)) (node (lf 16443416757) (lf 8781442890692871716878) (lf 16443416757) (lf 16443416757))) (node (node (lf 6510092319) (lf 878307492533633076) (lf 6510092319) (lf 6510092319)) (node (lf 1400987) (lf 7379562415175108132908) (lf 1400987) (lf 1400987)) (node (lf 778267) (lf 1130512370469748792) (lf 778267) (lf 778267)) (node (lf 3482023) (lf 1153022669743390742) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597579) (lf 3408159) (lf 6494001601647080685604) (lf 1597579)) (node (lf 10773348923200854310916) (lf 1144014369366499382) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12684992669) (lf 8264961095818015064110) (lf 12684992669) (lf 12684992669)) (node (lf 6510321741) (lf 1130533261996294212) (lf 6510321741) (lf 6510321741))) (node (node (lf 3020136461) (lf 3359063) (lf 8707908134668730171440) (lf 3020136461)) (node (lf 26941055131661) (lf 7895918115857467949080) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430036103) (lf 1130481580922486792) (lf 14430036103) (lf 14430036103)) (node (lf 7315693605) (lf 7305577260705321746440) (lf 7315693605) (lf 7315693605))) (node (node (lf 29139004497941) (lf 878288798956634136) (lf 9076843033735778336848) (lf 29139004497941)) (node (lf 106114751783085) (lf 6641602571436743295004) (lf 106114751783085) (lf 106114751783085)) (node (lf 8707854109071898132676) (lf 882790748645785614) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 8707502790911056789516) (lf 1957999) (lf 1957999))) (node (node (lf 31337759285257) (lf 819741998096760862) (lf 31337759285257) (lf 31337759285257)) (node (lf 1405154423445291032) (lf 7084360459103108497438) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 134704470204565) (lf 1130534359360454692) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577896633) (lf 6493992585651732906004) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 11074084997) (lf 3457325) (lf 7674737337554715590692) (lf 11074084997)) (node (lf 10847144907794593103878) (lf 1144021520621748288) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 17114341567) (lf 8264961099116549947444) (lf 17114341567) (lf 17114341567)) (node (lf 6510338135) (lf 1107994367903711259) (lf 6510338135) (lf 6510338135))) (node (node (lf 918828892453707908) (lf 3490145) (lf 1153029269094957112) (lf 918828892453707908)) (node (lf 130304007577765) (lf 7822203197156533583896) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912455614661) (lf 891787497707888648) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449944167) (lf 1153011673687425032) (lf 7449944167) (lf 7449944167))) (node (node (lf 99516339626117) (lf 954852741401444376) (lf 9076897092324469669996) (lf 99516339626117)) (node (lf 64325255864371) (lf 7527082315773431414812) (lf 64325255864371) (lf 64325255864371)) (node (lf 13624729743) (lf 1130485979774369812) (lf 13624729743) (lf 13624729743)) (node (lf 7449976881) (lf 7674737324360576057356) (lf 7449976881) (lf 7449976881))) (node (node (lf 1269907) (lf 783720904101576748) (lf 1269907) (lf 1269907)) (node (lf 12416622745) (lf 9371810767442782191646) (lf 12416622745) (lf 12416622745)) (node (lf 16577650839) (lf 1071947981182058534) (lf 16577650839) (lf 16577650839)) (node (lf 2056435) (lf 8707745989688981749780) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2617434119) (lf 3359035) (lf 9076590809066900946982) (lf 2617434119)) (node (lf 15637815463) (lf 1144026463994478659) (lf 15637815463) (lf 15637815463)) (node (lf 1153027620231151800) (lf 8265042165009354391606) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1585320401457348688) (lf 1062977065811017832) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 122893) (lf 3457393) (lf 1153051259327840312) (lf 122893)) (node (lf 61026049810471) (lf 7379562404179991855128) (lf 61026049810471) (lf 61026049810471)) (node (lf 14027399305) (lf 140754333794312) (lf 14027399305) (lf 14027399305)) (node (lf 16040911015) (lf 1153022668803866632) (lf 16040911015) (lf 16040911015))) (node (node (lf 47832447049751) (lf 878297595318222876) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857884217955877012) (lf 7896107269240841109532) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510223437) (lf 1130538756333289492) (lf 6510223437) (lf 6510223437)) (node (lf 16309182643) (lf 8560027918612425900046) (lf 16309182643) (lf 16309182643))) (node (node (lf 999903581552459926) (lf 819750800632234030) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564861) (lf 7527055302971760164908) (lf 1564861) (lf 1564861)) (node (lf 14295834777) (lf 1062946276330831899) (lf 14295834777) (lf 14295834777)) (node (lf 9445881521099197104318) (lf 7674584207470803320854) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 9740205143286557491204) (lf 3260743) (lf 8781478938181588418608) (lf 9740205143286557491204)) (node (lf 1044931881714614408) (lf 6715317487938654404632) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 97926681115943859833552900) (lf 8265096213702441074752) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990887) (lf 140754334629998) (lf 1990887) (lf 1990887))) (node (node (lf 663561) (lf 3441021) (lf 9076861041537218084932) (lf 663561)) (node (lf 8781442908838841073806) (lf 9371900836136794882072) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827885064449117683724) (lf 1130531059214909452) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040943787) (lf 9076734907762302648328) (lf 16040943787) (lf 16040943787))) (node (node (lf 118209782210711) (lf 963877533110681628) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107859607) (lf 7379472335485979164702) (lf 101717107859607) (lf 101717107859607)) (node (lf 1744981) (lf 1130538756467507222) (lf 1744981) (lf 1744981)) (node (lf 69826975260727) (lf 8707745986390446866446) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 532509) (lf 954870335466537012) (lf 532509) (lf 532509)) (node (lf 1548349) (lf 8265006130714777223212) (lf 1548349) (lf 1548349)) (node (lf 1810643) (lf 1062950677531951160) (lf 1810643) (lf 1810643)) (node (lf 3211529) (lf 8781532967083465801750) (lf 3211529) (lf 3211529)))))))
set_option maxRecDepth 524288 in
private def p36529 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20360b1883506c32364406435d86c20f841ae51b78c9619aa0c4c449236d06160c4801503091c76273854a8e33006c05491708ceb1c7433a8718a55f18a405191ff0e1a0ac4956c901107f238441f52ab839604348b852a98d861baa953c8cd11ea21ec92452a585120ba2951c6b90465163e2c7861891f70a2439482e911f623f442152a18dbe4a7e37c8738a53b023c05a41e187ca0f7c32781e0a537033c012529981463d02128c443088e094294bc70922b14a5694a893103e6246a94ac1ed040a2682903c345240d4a4e54b8a93072a2a52948c441070d4a3e33986750e714a3694681ed040e2e62946cac324cb07d45485163a2c60ba241ed26510794a2e362806325131bac92bc7ed1199418e36186c520c5087e10580310552087a78ec10d02993c6e78d92571e3a03dc7b8528787820d62942c08f01b54a0e3288618a503023c05c527fa3260ff43ae8336a4fb2ac40f68b86a4f7426484d873b212d488e1ee922311f1499647e890aa31706f48c58618826304c49325279842249de37182508a0b10ec28252758bfa18042a45273878e118a0efc65903bd49a62329268a4e30c8c230526f922621961ee887110c949b61bb926b921a21464798850a4d3499c54581e71541499e0f681f91631499631b9142a4c74984931820903ea2a5a931d261154207cc573526183da081c1028bbca373111c8dc523ba47623320e7c1bb039d497e1e3845aa4bb10ec39c415182a2496e104820704022a0292cd259040a07cc0ff8a76a4b3496454081e7152d49660f681f9161d495e07580df1e59495604780b6a4a707040dd80b69e3703b407c81031e35494610982930049493e1b48240a49b10ec22d47ed8fda21ec3ec524b802e1a42924c6d10fb311a424942f385e61f6439c524788d2018c24a52459052239646c88e4a4870cb41fe524184221b7c348523fa2ca1ff291ec1150b6a15f291dc7ed10f6124a91cd165119948de25b84ab198548d614882faa46738141a18d5ca46301942a5522f8b0648b647f889991e62262915c73701b6152a914c46f09b2489e020848aa44b1a443df875b0c31488e484885ea443109c229521f880e1f1290ec6210f8511ee233847aa43711a42485219904a485e47a887aa42b082c10f521380ce022a908c0f101fe03f47964f91833606540d08f90a41f0194035854a9a7b34f4652818f194134f60cd81951a791d663df8758a41b119c34c84b108f5482e27385208eb31d6430c520986861a6c01a8220a40f083402f8367047e48161cf9203905e23d442b40bf8cb6112c3ef40bb8176002c05f516b888645aa900c635090214828ffc4110e1a1f228fec1bd03bd47de32691f68a0b0a4418f830089ff13fc2f78504a3f7187432f51f98c521c1c8ac51f78f7a1f9c8fac43f0fbd1196103820103ea29da0a8c151151607fc573415183f208145ab414b829600340a8446388ca0f7c231450b8096121a049c0930a1602e28f9d151116d467618f919ca3e311243f051ef8d5612128e7c69b043d473623891ce8b3716ec250458d8b1a166c30c466d8f0a19b43754005800a00048e651ed865a0e228f5c04b029947a64138858a3cf23d446651e5821a061a3f0c7bd0fc1478e46c885aa3c311bc107804d0049477e2ba8618a3bb1a04339848d0ad6122a8edc6b10a3212128ecc6350c31239e8ea86ea8fe31fc447345c18a5614c42e08618a3af34cc6988618a3ab209c46751d38d72013424451d1916a21da413c8f7104d473e2de84c7094120b6086804906aa05323f9c7f3105902660e08098a39b1a6437591a708f9472e31884e70ada14828e4c2250049471e29a8533060147163de82510dbe1b8c3f051c38422094240cc63310314706148831d060146fe20f81cc828305040988024a37b375c29a8dd2839b18dc0e651bb878a105c191845aa37319640de80d903c146c60dd91b0a36f1ef432b87370fbd46d610886e504a11a7634c869d0ea946be0dd91ae9017236440551b391ee21d244fc909113d229e47e883c9147230445347f58fea228a429c8a71182214a8d8c639235f10640e751ad864211728d5c877116a20aa8a2c639228946a600280010d3211ec37591a790ea23dc46751a58df21c528d1c3212335237e46f87509097212c47988fea3430a4417e49078ff2240a46fc9071212236a3fbc7f711bd460e2079182a33f454447c519d882e116a8cdc3c508b546661dd9148a32f0e441f88304a32b02bc0e75193842608541fe519185220b3a8b7c42522dd205647e8814a31f45ec229518d8446106c164518b822a077a8c4c47308ea18628c3c5730b55455e8ab8754a30b1c2415851838c5a460638487c8a2ff0cb48bec29108360ff28bdd15510d545e65888a99174245de20e8137228545d620d822305a145ce10281ff150545c60e781cb083a05328b7c32906ed45b631687c6a2d706f40b681dea2d31ad42455167904a459647a882e90df244c22987fb8ff621ba461c7ed118619c28b1c7d322c3243c423c8e1108d457e17488db10832424420515d821a00928adc1bd03c145663a887c922af23748aac8fd11f52076484881ca2a72444411c8c1104545464848906a29f116c8a6c3e10711452e1dc9149882a116a8a3c41b059545160dd80b31033107c0e747f98ff220620e6c1bb027207328a1c1bb0399) (ReplayFast.packedGroup 6 0x3aec96f81ab00aa0dfe12d902483574b7c9848ebb20824d847ef81ab10024124360837f267d21fe10682e1047d0dfe03a9041034a0d8c1bf9025041a4d8c120480183564c249b08fdf00ea4b7c75d86e107024bfc43f41aba6124d847ef807525be06ac23890411006200499d8867116a409446a8837041a1b141208363030e003437592c90d261a5c34c9047258640f29b2c46708f94d8696f904126ca4094362936120924b2c9b1c83910ce235437586970f66411a9b0cebb26c24c243709362a6cb3aec9b093090dca4d8e0ca887ea6c34b7c8208801116a20dc99d902525961ea4824533ba5be4d3c12d902ca5bf4c242388ebb208240e499d90490d824b7c0278055204a1b9425084c1207a001475d8055204a014c7ef804f26124d3c81680511eba0bbc8da821108e203c47939285011e05dc01280431f42412c2c09358a5bf410481c933b20921b0498492df0dca40941be88392096219c46a86eb0d2e4d663d69046a6774d3c8168ebb267601540298051204a3f7c7ae82ef26b54cee98486e125bf4cec75d81a110ff4c24238934f205a3aec820807f005e21fc81e84c125be128299dd30908e24d3c8168ebb2082200c9ac8867009e0154029805111aa40947ef8f5d0dca0bbc250935b26754d669848471269e40b482088031002219c45a88d5106e4d6403a936120921b041be92c9204a1b942505361a0821b8499a92c90d7e1b14822930720494d7e1068240a6b3200445a88371006219c46a930908e241047ef930f204a01dc372934b09424cee99d9048a61f0834362930ea61340fc75d9359110222d4469930901e23c9a9accebb00ae4d62984d04126864aa48238699207a16540239308a6bb411c34b923ba4764aa2983c2f126b54bfe0d292fea5db083498382e125d9124e41c88671106124a9adc07304220e1493b52dfa5be0b02984c46f20821b0c95485b90d264c248215359a0824d5e36187d8a6ab1b1410682411072219c336c8d511e219b29a9c8031022000a9a8c0d100494be646c885b25f14d3e07e8ebaa5b3083496c534d80ea12829a5c7a320954d26820807725c640949749046a68f1b149775345a08e1eb482553438d2e4aa29a0c7b720954cfe7d0802b267b066c03f533b8d824b2299cc73723e14cde41c867110ce232a986c0752619162e2c586188a8b151430c533588e201d42e284a0a563017c9585203a4060e82991c0552645217645a885ca5e7067c1a392048aa3139c30c454d8a9a18242a85041a5e64102999c6a10b021db2902c369240a0df2406c3710b4a203497a52f18d564bc2474c8390eda219c474533181c2022c01d8f268dab018c36a532f8c9a19aa978c59725e1217e484885f07b94cb654c932d15754ace959922920794bbe10692eea65b111c0ed531f8f4e4c7a995c36725e94ca60d69324a64f1bc4045506380c6418c97a5325807a022a991c6cf06fa1d5c3c288c510714c863ca838ca63f0e3498ec19715a94c6e031837d20c7418c41c53199f4240e4823835d068e2b2a98bc46f09154c5601e9313833a3e8236ad2f506fa0d8c36a9048a62318dc0e5487d90ea23dc031887ca61f0d9c12053098a3a1232982c46f008e4c22959c5970b324c1481e524fa56601fa1bec20d249d0dee1bd837d056d077e0ef9284a61b1b5c23884cb256d4c2e340868300494b962348371258e4bd49728880a6131474244451b8a36143430c46d58b7e061a2cdc4710daa132c2cd53078d921f62982c6a1208d4c0e3c38690a603195c3f048c590ce23c243bc8f7118a19c23f8c7f110ed4bfe0cd8fa090fb21f492452fd841a0154927c6cf249d4bee37c8716a3cb119c017847c834b06948f252f988a20e82978c46f25e14bde14c83fca5e3012c97852f5841a1b4412052f38f6a412a978c4d709154bbe16b823ea5db2204972823ea567200c831c86711064922160c2c120c64bb475d80651eba03ac816827320724b3c8238069204a019c7ef8009002a0d9c0cb92e925663e8441781ad0b2e23d40a6885706720e7a976c0e5095e3d74038903ea0c7013c9768ebb00d601a483152ed809e03947ae806f00e2418e8319289207d4bae225865b23f94ba61b38347240a4aca971c00900321ad4961c59509154a9e2cb81488583013c81e92a71d7600bc25a80e51eba01bc038806d20c640fc7ef92e3032a4b0a15bc2c1056e0ff2973d1b310f94b5696a8838a54f40f4035903f00d24094831804f254d4b9645a8836a54f129c95392e3894e1baa970c6850e714b7e00480130d2a410c34c82c5207a147405c45b98d2a1baa2dac5b90b6a186296ec6eb25b7485c46652d985b208fa96bc74320594b5643388830fb1489e23884c5244d4b4e0758f5ca5a3065c81c52cf8d6a1654914516988de45a2001c05302c6000c03f52cd8d821d5c3c285a30b4a40fc23880770dca128425184c12592133481e88d31d7622d4029802f1002065403f52cb86e24aca964c4a309821bac34c903c90ff00b40148f2682c311a424a816106c221fa963c6cd0b4a1252962d2a900ae4b0e46992c180fe4afe45a8800871f1b8403584a0871b0e341f4838ea57b00ec940520984164822959c20d25654aee0c3800d01154ae6345867f256f16f425052b58012060a91fc20d047e48fc03f52b38d8a017c12052b1841a04240c983670482)) (q (ReplayFast.packedGroup 6 0x40f436f85410df211bc38986910a321d62002d041011a40fc361887b0926128c0838063204a01640d5826120721bac46888d910b6136481e80050afe097481680870196019c228847d1f4204340a6818706720d8c1ce447d811a40fc0838063204a06ac12e902d04c240e422890410d8621ec24984a300b21bac46888d910b6136481e8005100a032c108805d1eba019c2c0847d033a411c82483a10f060d8c0c2865901b207648e2887515d12016361846925ba1242249c1ab00b2023481f810700c64094065825d205a019c045803b112d09060b38024819706ac0d48058811b06ac2668241207241040d5808d0a8e032c822408d811a06340d5805900ce124c7ae4241811a06340d5805900ce4c54045408d8482016404686e50356019c23892b6811b01642de808c892709cc998902c811b0904046903903560164033847109421b748229041019709cc96b408d835601640d4824100ce11c425086dd208a0e3c8249041204a1b141068d9307260da40468f5d2576032c11e82d52652022c7d0800b0076036c7938443038a0e241f0832d039229f41a39344819706ac02c8067105e23d442b839f20964ca47d0834726b102360d5805900ce016c170837d106623b4402808b001a00ec0c18f2703a6023406542d3876a0612120c4cd03550596362820d04a2090202ccfdf25a240e40cb81ab25923f7c820816500c2016481f8f5d04ba4b320b2d2d1207206ac083917f20923f7c1b592c90dca01a447584a308e212842d1825d205a124c7ae81d508a205941d0885d101d0b3616683e305a54b4e300854e89274b240d5904104ba40b42498106a5a306ac13092c9a6824b22966d02d0927151c24952c99fbe409402f88eb09464b448129039208206ac02f810700d6412c3d69329208e4ba47d052b3803602d2475cfdf11d606ac083917f209221ec82092c923cf1b0412892ca91d741040d5810722fe4124360887b1fbe40e46ca9025035645fc824836b20821b0443d86eb119a23d447592cd268945fe26684710b760e3a47bc5fd0c02152a408c6c31022479c9544107a682041a471c6b126091b56220917e820f041c81c86d509464c4c0d59039031a4b4c47b46d591c640e4083903f0daa4c4a471c107208240fc0d5902500d2238c25184a7207a06ac0c6923b8082022a471c8e31f42410481f86c308d24acc91d48f7832e3f7a471d02511c623da964c8e3204923de083819d207121ee0d590410d2e1a6482392cf207920e6433883890230834234882f10f6090424a836302c3168c0c3410782c240fc08393412071041e82086c311ee128c253903d0b2e06ac967904724521ac49649025035a4b4c7ef803d06ce4c3c41788f510ae0e7c19c904b029a1e8c083881120914b4e01e9212a593410c0d5904104ba1d2481652c389d2149236ad2b3035606b482086c30dd6233447a882f261e3f7c033810d0da94ace0d590410d261a64959527789ce14920b1c7570b4a0dc40b14161a682058291cc6c325a923de82086c308d24d740d590410d8611a4967903d0d3248ea471c26103552316361925682c340e47d09041207e1b0c0d58161094e40f4967904711c606a47ef810911ee20463ab836b0b4a058e0b18785118a2042471cfa1207206ac820903f094e40f49679047068e010425188e3204a4ba49098fde91c7238c47bd34b2091238e0d59041207e129c81e825d205a40e496790470d2e1d5c22883a310b223dc3a488e320861db4358857f24513aee34c92889b2b0df4128d2390dd505860d581611fbe06a4128903d207e4104478c6990d864a22128c1ab259e136498c4161a0723e8481f81ab04a24094034816090eb1eb42314251a0824b949748251209111f601b90410d321b0c234847d0dd5124e3a1904488fb233c47b887508fa1604128c79d208d058681c9041207e1b0c23481ab02c209748128493261d05867d09041207e1ba4816827d112e4b4c08481531b2609440b082f9208a1d0c8204161842241043619277250a41240e985a502c1094610882490486094244bc0f71e4d1c6632c848b89ce1522160c6390e3106ae75d90410356128c25a84af207a40fc23782c1009e015402990251fbe1b9495b42c1a6823aec82081ab096a40f423784af207e128c44b85970096122c33982c11fbe16f49a642c19d7641040d584b5207a11bc44b85970946012c24586b5208e142c257903f207236546c981990582168c2db85bb0b624124360836b0eae1e1447588f111ea219c42b881109ce0e7c0b186190672041c31c814e85833aec82081ab096a40f423788970b2e128c025848b0ce61a4c257903f0582128244bc1ab09463aec82084b5207a12bc81f903908de3e840cf88970b7a01d425092b90ce61b843729049204a48149798339208e23562ca8778912f40e475d8fa1033e06ac82084af207e3f7c08488970b4616ec82486c106d6058c408886711e21e143ab9344912f06ac25190411d7612bc81f90391f42067c25a903d1fbe4d2423786e909421b941404801917219b647e88968b3b0844140458f8eb2186408a857c84a34a1412881de86ff16742c741aba69e40b475d9041261206ac2d185bb0b7a41247ef880120720dfc33688671006204446a437f86e20dfa46ac195000520061b581990cda219c9a9466d8d8219b20d5d34f205a) (q (ReplayFast.packedGroup 6 0x4bd278cc25d04e609a4827907121ba019497f84c91e32444a97fc69b0d8a022c97f8fd711ce482297fc1a3202e017c6c7c3671b1d4bce97992ff224d4c6680b8fd725d244fa98ac137083a4c4e31c9142a62314d4889530584ba41c2979c25d20e21b14134904f04e6437498284a325e6135488990ff1fba23347a65305a28200ec032808b0a6a444c98284a721fe19a4984c5130ae14c167ee92c7104a405c90481a31fad4bfe3a690a90e8244ec12e90710a8e444c255885b1102234c36292f584d2413c34d86eaa5e7132489387410a8e44ea294c03f007a00ec8278fd71e923d5c43c874d0fe642a4904827321b9148e29186010a514bb6368806305b24652972c5fd0a914b7617c92c58dbe470a2c9c02502ee036a2c5c5930b15032e96280cb25ba001296ac3af08b5492641f83dca0671d343a09032a3df0cb41ab51e78c1a185c2a551b58cfa1c4a81dc169004940de21f8460a04710f42305021887a40e27afc63925993d6e279920c9eb311141fe4f538d621c4a75dc05f261d203634c91e681972034378880d09464b147a98f5f0d8a13347ad80cb09b23aec7ac4fe1919a3f7690b885a9e9f196c8ad4f4d8d321baa78cc85b0d32485c46692a89b1f1a640b2480d901a001496e8d8e901b363c132800523de3c644068d8f1e9e098412e8f4c9ec31a5c3754f4d800a3d847a681970e9a40ea7a6c1d51e993d8681381d520453d5e01991b49e9f09747f04d8fa3de363c7b0880d1e321ee47a98f4f1eae0d9c98f4fd98d424d926c7cf6125aa47bc78c880d04f2363c7ec8fdd04f240849249023832e3d327eec05d20924b1c8134d8f84f24abc811902b206e0b5c6c78fdd03aa065c99652d584ee3d828fad1f5178a055462e51f582b2055c5d54f61a58a3d847af8f55239b1d340024f61a58a3d7c8f7880d000a3d3c7a98f611eb609cc96a4f658b2e4c5a7a6d2671531203600292c5101a3d4c0348fdf04ca4732406d1ef258a3d3c00292e5255e47d49788f4d02123d6c13c8f57032620347b252e5a39a3d7c7b0c06b239e3d8296fc04125af1aac24451c58c1219aa78cd2c5238a47bc78c800525ae4b761328f5f04ba1d347aa52d79e9e3d4c7ad81b125ab4b1c7ab4f658f4e3d92968c7b508c54b3620c9142a59310f40ed4fd980ba4b247ec4fe19fc21d347ed52c9a0923f6a963c36720c54716002806b1f42473c0768f5f1ec31d047b04f63865e045a78cc0051e323d8c00280ed23e93d8e0358fa101da471278ccf19007647bc00292c51e9e3d8c8e686ab0bc24c5a7b1c18d00d63e847ef8f5f1ea606b40d892cf1e9a3d5c9748f62a58b03b400252bb8c72072a95cc64f03b94ade35892768b3f167c8b452af80d63e82955c65b03c513a62748098a547363c6c88618a32f11048cb52678cb2077278ccf19000949260ea8fd8a47f003491ec067207947d67ad84a51eb147be0339047001a021481e51db80b64d1a8e9c6c5047d473e36e84a0a39b3d7c2558f5aa38b3d7c2588f58a36b13d4906519d80ba41228cac83910b546163588488a2e3043481e516f8dde1e9c3d887610d2145b6327915aa09718cc0e54f1981da03e478c504990b61b4416b8839910620e411f504780ce41160d4808aa087192c38e50418f6a40d281fc6590896456a81ec183030e110c81cc65922b540b63d58462a04b079c5b04fdf8dca12827d0c6d70941163e8c4858e9ebb01b495d4f2780aa48fa6cac4af2589364e0dd92aa921306ec8b848fd8d8a365247ac6c925d923ce02a9204901b018c40648ef88224aba470c211238923662089184811b11bc04648d786d24c8a465c05525e5232603192e4918f11a496348c180c64caa45fc20b239d22d61039266916718e48ca421d84160872110c20b0441071e0da81c688ff119c23f4871872a45ba0ebc1b703ad08ee106823a892b11a424a423f841a08fa11ec20d0479125e234849690ab21c442a481b90e2206a430c8c110c1224e46088be90cf2304449480390ce200a003c8b5000d220645a88808def238437b489191c22242444c8e11111201e4708806910f23cc443480991fa20223f7c8fd0fdd223647e888c90c72424431410b9212042a426c909109922c646c88ee8def235c37b4671919619c2457c8c90ce122b646386708bf722bc2fd48ab916217ea431c8ab0bf5218645985fa901322b42fd43dd90c60f723f7c86107b9042e404810a800f1fbc00348ed8d0a1c52475c1bb2621225e03a92b890f7018c97a438f88e20e3a43ac20f2545087e34f821e90bb11d491e485b80c64922285c46f0a15215e21d919c90671ef48fa482f88de476a40cc46f23dd203e03a91cc8fbf06ec40c4117837e045a3b0c7bf0ec10a6e109829a8fb71ef43ed47dd8f7a1f72380c7bd0fbd07260dd81c8839706ec0e541d183760742119c20f0465121e2378486891b11bc246457d8f821c02250c47109410cde10a83368a3311d42be41dd837a07720f1c1bd03c5076e0de81da8927104c8b6448988de1222242c46f0909124632b933888fb1b8499a40bf8f7a02fa0d5c0772369041e23791d2819701740318f52811b144c244405987e20fac1c440058926128c046903f08d2410436180050b46124444088b511a619440838063204a084402e8f5d1b2606ac12e902d100a16e43a186930d2e1a648219045208e) (ReplayFast.packedGroup 6 0x8fa787c10f066d096e03792dc84a309447878f8904b614ec979534b885a0f76174884707b921f62b0887c9fb316047ec5349805e365299ed2bf11a64cd636286eaa613217c41d82b0a60b14cc29251d390be23e43e25141896a3d3289fc45507f921f643e847aa277134498448298d7220a289ac65522b5449e45085a6a227011c2434f6589823d9287fc6970056067c6ca50a98d364d1237fc6ff05353e268a08f88a09f00bc03f50178c323f5e08885189e9316f42608fde9053013498b425b84b620a47a445b78a5613862db85b10c31096e270913504a23c3c12d84a3096e12bc25a9127222643fc0238513011a041c24386930ce61ad4827857f0b2e203c89f802d1fae405c1a48191021204a6094822084b745047c4825b2226138489a913b0a6a42a28a0c25101ca3c3a86ec2e123a5023625f808ca1531d04893425ba60a009c0238045008643fc827825b1fad41c60c8807e84b70944787805704b64afc99e425b89c244d489d91410e8642a434c883710564cb445f90dd053a1164192825b05aa474c838530584a23c3c982913b04a23c3c02b84e1226a1afc99a87d8a68f165c2855335a66a449c04782511e1e015c4418803268e01fc07e81a1032a066c10282072152437480b8fd700da04348a0866908b228d451c8024a68f0944787802d005e413c87f93418d7213440465335a27613843a0913489c3094478784e101fa42a298fc6ab09a602322cfc04b0b3d0236023808ca63b224445545458a7e151296cc6cb25b14c3e1a2930e89c3094478784e101e23d22988c6a508f54c3e3518220a5ff0cb41c5528b8442202e8f4839e8253202c09444e184ea4374945913b04be41c436582511e1e0154135904f005a4bfc987823f05c23e2429a911309c2493a987c2511e1e00b441b92bf00fe1384987911289c3094478784e10952011c87f530f84a23c3c29a930581ca3e2297fc2511e1e4bce07f9126a51709440d08f0e905309440788f0e89c3094478784a3095a12a4987425184a24c7c88942519052437412886c32669094641490dd266a4bfc01d882921ba138485492f3002601a403290711f12476c41888270e9a449c26f826d209e094425390ff0a26121c05c8597053a3f5c01a88be84a31384854928b25e601a483880651f1209448ed52f3a5fe00ec41490dd0362022c27092f321514bfe41490dd04c241c427090a925fe405c02f8279226a1b14136904f1e9200c415188bf104a45949778f89047e0b6489d874d26094bfe7a4882921ba1384854826d04f20984827913520e21a6c3629345104a45948ed8f8925fe137c98e9310a5cf13bc3ec92e708f541160329044905320a49a09134a68b00c41519214a6831ed48a0532d806e0d0c110531d80c6019c0d484e12152022c013803f0076413c7a482a3242a20948b2921710f60d8c7ae85a3092d4c6602f836726bd20a627090a910524c72945c6990d2e43fc967913e905320a483884e121524cb487f84d9251612ac893931900ca3e248a086690ae2144c0708f48a5174cb487f92cf227e1a5c414928b20e14cb641490712513018c3628699094e4a22414c4e12152099489a882925e7137c97f482984ca44d49a08257209e20a41a28343227e3f5c967803d035a166487f814d021a405c99692f322254cb6253806111e14bce27090a904ca4cb2414c265226a095c827869b10524bcc7eb482984ae413c1329135268a01a4904882923c64d1c0455345808200fc87f9345209d4d069a093490f6244d29a4d341259e43fc19c934504ae413a9a3c4e12152063422883a2a68b1a6427090a926764c729a0c339072644fc12b904f06ba1a8c979531da63a444a979c069209e099489a92f326514cee01c84a726760882979c4a3099a136488990ff255200e497988cea67f10ec8a5533b904e233c95453398aea4a0a99ac27922694cc67ee8824a63f4c7c7c484e1215214d489385470e8a44ea996d31d22694cae1a19209264747a41d1531d8e9a1d0c98e9126a63f138407590a8a61f449c87f86ab01194c1629d9126a5ff1d3489352f5882e116c1f582ce8a5349bc3e744e1a60a09cc86e852909c23f5c13b8269226a413c36292090d36239a294c5291f12016c2708fd725ea449c13990dd25fe43fc01b8269209e1a941a18221104a459413b91350d8a4c3c253823f202e444c170880f0dba44ea97fd2ff04d2413a97fc4e11fae128c13990dd259e44fc1a385291f12016c01a86a3044220948b292ff26324c3c0339016a63b14cc89d52f5894609dc139913521ba12ac258911321fe01ac98c44e189c2444c03584cd265113860d6803d04ba41c4270932904e6019c13b826921ba0e3480b9135209e230434d8831104e4bd425584a7224e43fc2cf8597227e121c1a28513044200c47a452f586ce4c72270c4d921fe138489a85291f12017425188f0a5e7209c1104f198cb247f2294c277226a4bcc87f85290962129c98f4529a5e643fc134904f04ee44d413990dd04ba41c478c8529007a449c7eb9209104a3f7498852f384ee44d4979825d20e24c8c25184c522263f8497a532384e6437413b913500ca097498c9070a63f4c4489353198082022c0c692cf265206a498c480b901620a278ccf1925ff09dc89a52f38d8a4c1278cd2f31e92097483886c51e32449c7ab91b3119e)))) (q (q (ReplayFast.packedGroup 6 0x7044e089bf004950761528ce4a8170824a05541b8426084417d40978c6e025c047861928330f9c0e7541782f205f4012541586aa4ff2a09c46f08e6147a0bfc4430caa05fc8fe54118c7e1904641540f888605b40ed540d8caa05bc0ee42b38caa05bc8fe42af85660f3c157540b840207d45875409840225a2a03c4e70a4d4e668778ef9095244129bfc4a509663b52087d39926fe043a54cc2470719043e087939915be07b454c522d8c4a1dac3e5922d0b0d5016270854a8b6716cc30c45878ae6161a9ccc10f1532179c0f99398a8071e3c22286570fb950063d1838c909704dc1ae434d90960d329ffc6af0e2a1a143bc53fd8d6e08ca9fdc651093e154a181c78d0ca61f7217fc30307d60bfa9fcc13911d54f5620e93d4a3ff187c9c491fea7ef090c1c653f58182075a9f9c6ad04654fc62248700a7db18cc8bb53e9921a1f429f0c43f0fce4f7a644c09b03912126144830b11dd043e4248a99021e4fa464451a3864e0ff2812c43b234532261e49025083207340fa8c05191218949f693f1185a10ec9f053f188221c249e393bca7df24043e453ed8136028c8d88c86a7d74ef4174884110754fa62f38848a7cf1fa47a553e588764f8e1e492dca7c30c8422d47d58c9210dc3c187d4a7bf10541dd845ea7bb11f47ef8388a5ab4b5447f53db8e524f6621b86490fa54f5e2768098a7ab04dc0e453d38e0e157446f5363881e4d8c3b5881b120a4eea970c67f25c14f4621c845aa79f18a43e453cd85124c229e5c11127931d6c28c53c7a55a1f229c5c30d2719454e20a845e8fab057c3ea915303ad4cbe3f3932e90932a6442487e927154f1642f883b05594e2e0f6938a90932a640f68848a787229c46c5377877a117a419c657106521269bb8a99021e4e2c20c937915aa10bc55585d115de191c0af83c708c6117c1838321087e2aec57980c905121ca442482e8a6ef4ddc54c53c18f1e1f729bbc1ed03ce2a0a424c1d7104621225bfcedf01ca3df254cca99176a0f1c5bf4bc98fca06225e1c5010bea197a5c8c419023207225bfc10f16fe2a645da8b9117864f0422d843b087e2f225e1ca99176a2e44231841916221fa45e152dd8832117a5c8c30715322ed41908b9126ee2f2696e8bc8a6ef2a645da843f021e2dfc384841126ee117c20c8b112306027c480883f27794dde54c87e517694b760878b7f17220a2438484110e524ddc96e85ed0f92456447c80ed10820ba296ec7290fa6237c48780ed25b94f06183830d08b610ec5c853bf864211829dec289061a0ac254cca9926fd4eee38686290f954ee631491fea76f139c28f538186521dac1a5434f848a0092087c10f069e4dfa96ac8990b0d09361269290a3eb001c4574bc588561f421a7c10f069e2a6610485e7178d043e1a7810f16222a645e1c201178d2eae21c92d495330d3c0878b1103f2179c54c410f869e043c5da4ba1881a1dac3e3410f869e2e8454c8207178e043c5e487e926de4ddc5c8841717422a6439493790bb217445d58bc323ea2f1432285730f061f542d5c8a30b554dee46f87510bea4e0446e5179875a116a5e0c72923f12e868a28bc1031a070c20b8ba106720eec09b9179039218cc5e3855f276e0af4162937b0ae20d743d69128a76f0eec22d846307d21eb49d04ba1a37e2f0c5d0876b27762e848a28bc1237e2f0c3118417081a4ee448193b7112604648a18633178e157c1e493bd057a0b149bd8571000a0d0c86653bd88b610fc5e486410cbd4ede31193b6a7772e848a28bc1237e2f0c311841703920464206876b276e4ee69bd87caa76f23fc44c85870ae6175c5e2434f83da0d3c0f98adf0bce4e629dac22306ad4ece39487d2a7630cb41ad53af91f220740eb53ad8d624c5a9d5d18f0f8d4ea61238386a74f114c8bd87c8a74b4d4c27d526ba4d61f429ccc1f518e54e5e38384fa869710341a587c6a6e718cc8a1410f882e4dcc0dd92f30c66043c8a1434f869e4e5c2f39399087e1f949d1c417273f0f2422f539983ea32329cbd39727324e7a812c1f520494e7e42b939ea74304dc1ad539f8c9210dc0f381f516c230b48a287290626321c9cec56127054e6e1118358a7330f241a7536f882e0c7c9b75397869e1fa49cac3c927270c8c2315391827a0d6a9c7c06f00494e3639488dea70f0204142534f8cee4d3a1bdc56123f10d3e20b81ed270e0c7c55d81e703ea03245418af103764514979863322860b140878af30e521fa457585610e0e44a489e853b1f15043e20b87bd087e19343f382b70fba117c3ae810f069e0dec19b538783da4e1c9c5c1f515e14e2648188930cbd4e1e3f49272a70b10fc3f28460a7071c1c46fc8df0fa54e064468500a6ff07cc1028a98a6fb193c8b5537b8e0e2f029bcc4390762117a9bbc435086e2e421a5c84b06954dd61f882caa6e710fc3f38460a6e3050c8a1536f887611829b6c43b06014dae31992cca6d31e0c3e853678652217a98ed31d09f54d8e2048623014a4d8609381c6a6bb071c9acc891102d228e4518910a6a7219c481534f8d0a1c4a8a4c439074a45229a6c24305f54bce31991ae9fcb18cc0e74ec188720ebc22f4ea99fca3b0403180611d513b067f28ec100be3aba7f2c05300aa015c7f252af8d4a4d12267c4cf255d202e987834510154b7642382e8a2bb01b48ae4f898da2) (ReplayFast.packedGroup 6 0x24524c8c6b11ab113d66718ddb132233ac27a8b5b196212dc2578c0296b7010401e8dcf1a8a129c2588dd3038a46f468c8085037606f44f48d67031e075453b49e9837e06f42de818289eb338c6ed89911b5a009c6758617037618144f48041007e00f46ce8dcf1b0a35146eb85211eae13d443c87f3044248246e581b11b7e047c0438b5a9b7f021c5754dad8d321a6c6e7804d1b09347e36086ea9323347c6718ddb014a362c6e781c1037e36b40128ceb08e2374c2538d9d132136b60528d1f1b16373c6718ddb19d636b42538dd30a6a037c68c4dad841e084413f8d9d837a137c0874d8b8d6213446acc5110911347e0528ce31bb607040df8d1f004a19ec34483e507ee083c1648d591bae34246c584a309564c5c6e985cd0941362e107821104fe06f426c810e9ab3185c30285210e2d347e05286170c0a11bc33c86870a421c4a687c6a70e2927c61b489f09a1306fc0e0930a99cb19f438d49e9996203c467546718fe619c210fc00f00220fcc30986f922dd03862888674814b02940708ceb043e27a46e74ce38f6a37c2601cdd31bae14d406e8d1893d301044c8421f81c233ac6f080a5043e0aa46c2803f1321087e302861708ee149c0708ceb1bc213e405283e507ee0b3c10f899181e232c210fc1bb164a00f40e28d4481c302941f283f7059e185c302821f1a0227a42938e1d19c6333401f8d1f1322038407d84df1c99038671b80e11a5a339472684f5094a300a672c3f703760fb4673853b05fa339459180a11805339625382651cbd27060de810e9323087c1f283f7059e02944f48e1d19c6333401f803d1aaa347c30286170a4e34044c885331c9a13d42694991843e39bc4c8821f014a338c666803f07ca0fdc16789e91c3a340468f803d1aaa270472685352849270630286170a4e13d44e04ce3843e03cc68049e99a020104a1049cb81c232723f6c0fb1989087e1f283f7059e029410f80f70fd927060dd8b25007a00fc1f283f3010a09e45568357023e2fa23f6cc9b008200fc01e8d1f0e9233f43f687ab1a1d1fb66718ce519e20f9430283f30c2634241af85a10fd9087e079821f12ef25dc0738ce092ef040429d8cf892bf13e425a847a92b71ed472247ed8b020d245f5469f8a6a394210fc0a507ca0fdc16787ed0e7e347c6ce869f1a0a087c41591d112b601040798cd089a706ec269495b9a0a009c30b81bb0c0a149c71084f9164a11fc0798cd1007a02146ac812115591fb605283e507ee0b3c30b81bf037618140e091e10092149c39f8e211a0a356427c82a709a7071459240a5837e07043f684d3041e47844bb802512b602941538dac814b181430b852707ee06ec1f68d011cde270417e8dbb05b227a4052895e938309644c8c7431cbd256e1f283f7059e134c0e081bf041e009433c823303760fb40de899112b6452c0f489ca89a71fb41f283f7059e06fc1f681c109a6362c68f942b13820bf41088025209236b427c8dbea093347c0dd895b014234024e0cd1f1382339c30b81bf0c1a070468a8211004a11c42a94dbf88de1cfc7104dad8e7e341268fcd1f283a34026c5c4d30fda0f941fb82cf0c2e06fc1f686050382149c237802504220bf46738d151382347ca168d009a3f0a8c1538d989a2b345416d82d71b7d345630b860d0c0a184c68a82d923ad339e0e081bd01b5134e3f683e507ee0b3c30b81bf07da18140e081bd1bc233ac6f28d8509a60aa4293846f004a084417e8da713820b8406d8d188fdb0f941fb82cf0c2e06fc30281c10fda378467589771b0a0aa426985250a4e11bc01282110cf6369c982821f1ba62094368806322ca08fc0de898f0a76032468c44d39b0a0aa40df81c1285613dc27c8dd71b9e11bc01282110cf6122426a84d304fd25de6758de107ca0fdc1678617037e06ec30281c1041e478401285271b9e13e44e8809f12ed1fb61f283f7059e185c0df83ed0c0a07046c5941f0fda0bec6d6820f23c2009429384711a3e339c6708cf119ea016c82484a7095233f41388c9a9a3f0a9c68f89c09b5b0fb41f283f7059e362c3f682fb283e509ca164d1fa85613e46d682d71a3d50b66738ce119ca0b5c15289c0a84f0fb41f283f7059e362c3f682fb283e0a9c18989c08fdb507c1f283f7059e362c30b86050a7614942a3853b037e0704a1682a72856509c27b846f23c236cc7178025000a1b44031867b043e122441284a30fd950b629d874b19f150ae0df81c1139e27440125427a84e13dc2798cf0a84f33e427c8e14a83f0f941fb82cf037e0704a0f80251a02083c6cc82a303762564a1394298142273aa13cd010c2e1814292853b284b038469653058c2e1814a1293050911509626284c304fd508ea1185331c6d508e36880632845507e1f283f7059e362c6dd8d010c2e181423784710a4e387471b80330da2018ca0f8d9905461a944e8921509ea2094726916528474bbc29d8d2ca83f507c72f82712841507e6dd84711c6e018c368846f1c3a129ca0f88810fb1507e03186d1038206f441b91db047e34b416a80da9b17185c0df860503820844012846f0a4e362c680941f1b32095ca10c0f31999507e0dd82a313a202844ad4d8b8c0a185c23785271b16181430b846f0a4e0a9438389d09b1711bca0f82a713a213e46c582590e923862a0fcce504b21d2467e49c1837e)) (q (ReplayFast.packedGroup 6 0x98e6758ce11c9a339c98f8e1d19fa37846828d551a1e366435288731b76098c6ff932d104a485c0738d2d0a6a14ec71b8e6f00ae1b246a7487387ee339c67e83e51a0a355468782cb1b3237846708e4d00aa3564439916525b2508c7374d5999c2393498f8e1d005e06ec6ac8e3709524c4427780ba9ab33384726853501ce34b26a7c4a90fb1343e6708e4d263e387401781bf0382083c022825904de00946dd8dff08e201540cf8d0e9a0b33f46708e4d263e387401783f7037e0f940dd81c100863414165820f04b2088c0128dbb028e11c402a818d1a1f38dc254924e9a0b06ec0e080b499fb3384726931f1c3a00bc0de825f04d609d46dd8d991bfe015467e8825105645948e8837d1cee341418e928501ca34b2682cce11c9a4c7c70e802f037602ec27793110952166c71b4cfd8d4a06ec0e09215265a0a746aa80430169339e6808ce701e23332675cccd19cf0fdc1f281bb038209c413b8033059600ec05a4ce18c2e18342aa8ce70a9633ac6708d01008e33f426281c1037e11bc03580250cf64c5c68484a10b9e022a678c1bf0382084403b802499d7155430286170a3e339c6968ce11a02494c01d8cf099cf33ac6734cf9a82a4852673c55519ce378467c806519fb03fc6664cf98c2e18340e081bd01b60bd42a44ceb99c234042aa8ce71bc233ac0e081bd00e20c7406d4ce799ce3384680855507ee0f9418382cb19d7185c0dd8605038202ec05a80470a3d339e6708d010aaa185c0df8605038201146758ce699e303a46664ceb99d6155430b860d0a9633846808045037607046788de119eb0af405a4cf180ca04046664ceb80d601c466680e91a59339e8f0851f24a5338667080f5199933860718d2d0136019467080a505ea39bc3a082771cbd33860e081bd00ca036a64dc62d08261f2227ac83f10d913560df81bb254d03ee01980fb19d603c406f8cb100ca346207dc0fd01ee03ac64d806519c100ce01980fb01120f940dd83ed037a135422d925889ab00cc07d8089037606f41e3925881f713d407b84f5037a043c07d8ce701d6338207dc0a5006603ec15183f707da33c418082fd0a6a1352678c0a5006603ec15183f707da14ec29982fb09ab09946788cfd094e33d2269c6790cf60092151c6b1008213546ac40fb8066343c108942701f633e40528d050df2185c302852109ea0fdc0df83e50382098412b82c90546134c01286790e2d134e0028df907ca06ec1f9803d1a9e0d5c269834301422c7a07dc4f501f63822728c4ab0962383a704c0331a1e13d413294249a0b13d47048e5119fa1d0c6824e5189ea382407d8e510e863922916c4710a91382601982651a1d0a8e67c82a3000936fe091922c9a1f0fdc1f681c1037a507c68782fd01b5343ea0f84f51b7e382468785470e9a38caa15c67b0d121c52a0fcdbf09ea03eca0f5427837e07042378041004950963a68cfca83f36fc27a80ef19c138261f283f71c120b246df84f5014a03eca0f5421894a3862687c0a50df20f941fb8e090592343aa0fc48f0c2e18343a68cfd19aa1522704c1c1037e478430b86050a4200cc70480a4a393252c4c381e5136d38260e081bf041e00fc01286871b971acc3894dbf99f203dc27a4cd58d4e469264ec2c90ce9304e3ca838a92ef067c1a18aca8fdb0fb41f9859b261a0e2a019c977193613d401987ec92ef13d40198dbe92b714d4694403392ee00cc6e5476589a2507a019cc1307ee256c1f2803305921d9410781bf038211c48e44c1387ca0fdc01982c912b60fb412c80e185fa339a019c0a509ea038407e803297b7114470447658c2e18342a9403389ea256c05286a7193619d438a86f3038206fc3448687004a00cc3d58cdc806732ec66883f707da304c0198c9d06020b6c5ed403389de14d466086c904b23354350803308ce32a41059345104a20ac46191d10eca11fa5edccd507ca0fcc12c8263195232d41ac82a3068a2f6a609ccbb19aa1a8466883f707ca0fb430283f30c2632b417e82d919ce327402d9421009209bc65085a106b6304c65a5421995a32a49a2916725b1304e2c08347182550761d5835aa82b459c11f495b814a1be44ad8d0f12ee372e27a8cfd01e633226b3c0492829256e4bb84f512b6359c0798cfc9acf0f941fb82c90f4e029437c860d07da359c3da87dc9acf1b4c12c83f707da1ce429d82fa92b725dc1f283f70592256c66486f11381256e0e081bf23c214cc4ad8cc913971ed466e495b939612a44ad8e32939738643da8e2a92ef02941fb81bf07ca07044bb8d67139641248f082c91b954126299930b096a12bc824530b9982129c65d49cb9ace25dc27a930b193633142558cc10a8e272a985cdbf09e94c1698284b5096e3852982ccc5096232ea6b3cd6712ee13d497d84b72839359e4bb84f5260a12bc0798cf50a6a4c2a4bbc4f51ace1d0ca1089771a09372e3588dcaa84313d40798d66a83f1654242541d8e863942985c0e701e63382982ccd10e8613d26b3c4f51ace4bee3a18cd09acf359c65d84f525f61d3466252fb8a66330429d88f100ba32726b3cc9b09ea06fc0e091e1195242a43a1882719a2233c0e081bf23c232a434d92a91acd41262998e0e9b97144497d4dbf81e2040467c4d9d80ae12526b3ccc10e9a14cc6624d458df24902601c20f042209f25adc921013e) (q (ReplayFast.packedGroup 6 0x38428b85d10ae103862cd8cd9195232849868ca507ca0fcc66287b9196a1fb41ab819306d60d0c56385650ba630fa05bc605014a06f405b80e1043e03ec471930b021d087e07080b7014a06f410f82630066238c087860d9ca238bc2538e1484c7098c10fc1290d3d03860708605014a33240948ce301c2181466480b7014a185c3069231037a00cc4718873021d02de07086170c1a128c10f84d909be04a405b8ddb1c6620e46db854b0c2e18346f08548907320e40e081bd00c646746948dad01b520e603480651b6e46746944129801200ec01940b7816e02940dd81c11c3a04a205bc129094620e40dd81c1016e13bc05a829d11ea1a6443c91cc91eb1d3470a48e780c6355243cc0391c1120e66c28dcf00723862309c06311e9087e0708605014a06ec0e080fb1982332430984e3043e011c28e88788c271b0c30280fb0946134465d8699014a145c0dd8ce70176011414e8ca911ce118210fccc919821b0c10884a3014a06fc0dd81c109c611bc35880470a3a009424680bd009e165c14e82c7194232a401a8dba81c31bc430280e104ca272a070c0a50d4e18341f680e10df21b4c10f861319aa1ec401982c70f4e1ed43dc87130fba09ec28b87390116411c16a818d1072040c6f848399b66001472c8df91ae238bc72a86cd240d038607d80a501c200246ff446180721a9490a40e18066038401d895a81c3029401988e30d4e181441c87b50e26145c07084611ba6375c6f28da71b9e346403184a511e9118607083f707da0bf401981bf07ca07046568d150076118413c8bdb13c627940124cad998233146688cbb195a1294976469f8d3e03ea710c1bb0382387616380b49bc307040de82f900de036a6acc0192495184e00b80190d4e0fdc1f686f90da61a4430987391bc214ec6ac46138c1a0fb41f986130f0e1f743d587609bc3185c3068de10e71386605281bb038202dc05a84ef053a0b1c6c286a51c1311ec8d592149bc3035c2a54ce399ce03ea302c60501fa338a6d6c2d51aa93666692819f258220aa6aac6d1232903861fb83ed01c13496352932c92b7002401980450fe71ee413d460580f6029407d86050946238c6aa895b096a4c1482487f292b7181407d80a50946238c6aa8e190952256c71946058c0a03f46ed495b8202039c4ad8e488fe71d0c710469f99ce0292302cd990fe618146eb853501ca3462302c69f01ce181234fc5470a66375c0738d248c0b1a7c30287431a311a7e24780c10c0a1d0c8de46058c2e183430286130d3e475a6ccc7f3020203a468c85470e82379243cc0bd058e09fa3f9c0fb01fa374c02b80a5037607046cc80a5037607046d680b719ce02d4277851d1bae0a741638dcf241a361443c87f3117d36b636181bb008a36146f080471b9e36b436192e69bff185c3068ce70a91378605d829d1b7722fc90c87d89b33009c017802d1b9e361428e82c7017935de34c847a9ab3091417d4991897e26426aacddb096a373a696c4bf1a1f144408344d5809613523f8c7f1266521ce4398e489a0b0bbc2a94d019a0207a40fb89869a0325b40f58a3899fb06ec0de8cfc840726944ab8203136d33f667e89a503fe255a67ec1e703e625b2675c1bb037a502a673c51724a533860dd81bd199b260c0f389b290e7508471944d3837e07042694839837e070434386890049098e03291e68253185c306920f006502960528ce11c9a21cc6668e3700ae04a470e82631b3200e405284a3037606f441c807f116a178c0524839814a338472684dd1cbe333471b86c300ae04a441c8e1c999b029467084c71c9920e641c87fc84c7098c01f8ccd008a03c46804263814a3384726826310e7137c666426381e2098a41cd2171a9d098e0528ce11c9a06ec0e08d010ad602da094cce11c9a1344052cce11c9a029400482631c3a270441c8d2d00e201940368e37199a35dc2578e5f263e1aac97892e31a024c5c6aa8e7310e600a42bf8109032236643518349025121ce978931f07ee0f941f9826b04de0b3c1ad88749073098c70e8ce11c9a21cc06f8d0084c706f408780a5001200641318ccd096a12a40178e5f1c6e33c403a8dbb1aee20e46cc87b90f6237fc739819906ce202a41cc0a500e234b413580e71bc1098e052800900ca01ac6968e37094e397c13883f707ca06ec0e080df1a0202d413b82ca814b098c72f8ce71a0202946758e1d1072037c696483999c239340e081bd0a6a036c71b82ef0d86129c6dd8063107133ae67e8ccd19ce029467582731bfe022c0c681c1037e11bc01282111b76098c72f92cf2652411c7398d5525d235da67ec2631cbe07040df846f19d600941088dbb0d8a339c0528ce11c9a015467e8d2d0a6a38dc257883899fb339c06e8d00907307040de883899d707041318e5f0082333467380a51a0206f46758e370d8612bc02b80dd1a5a20e606d82d505de1f6441c8dba99d701046668ce71a023384726853501ba34b23b2c6b50ec9339e1318e5f19c239340de88731c3a339c01d8ccd096a043a673c2631cbe33847268ce71c6e14cc73786bf08e221cc70e8699037e06ec0e080b519e2009429a829d1b76083c6968d9900b60b8401c8cf899cf098c72f81bd19ce043a439c04710e5339e6708e4d095e129c6668e1d007621ce28992528d930fdc1f281bb038202dc05d80450595) (ReplayFast.packedGroup 6 0x1d8c3e586250eee30c2a43c09b23615216051870d055d520e6fc83e927bd520613e828500d2470aa3fc2891ba551f601e8148a8f718ac050937aa8db08d41c4533b8dde0a028fad46d0f910dbe21a884106dd08e609d933a846f08e411b91f4830301b40c042df885a454442682df10bd04ce099835aa8f30a2415554778fca4dc2a3ac6570e021cac3989200a8e71f949ef5471886a1ca4174546f887a456aa36c5ed0fa5374e2088dd3255a3872a35c42d086a31b2a34c65922d5519e47c91510da9519621e9198a8c710cc21a8bd8a8c32dd404f8c0ea8bf06cc2eb818aa523029c162929100495176148831d05954dee2b08313086a1ca49bd545b8dd20a020b5c16b24cd516615e8356a8af10f422f54558dbe1ce2a29c729166d51468a28c7a8c131824a27c0a70131513694d9266a89702fc3d28e5ea893129c7775447865a0e1a739c0671ce514062b08500a88b1964a21d1fd00da456aa20c41b027e02b40e4543f91f250f68a88cf0a8774a6c0ed54398bfa18042a9543789ce154a294c3650a5150d624c94338ca21522a18c3f1059150be01d808aa74304641ab49c18016036a3c5c6570f16270438053518e523c5e383856111be47e43a8863d079e236c8ad8841274114a6216836905ba14a23bfc65923fa4d448ad46f3883608bc09f83568ce33c247898ebf1dee3c5c34d86df0e721b0c3bf821d0de619c2a16c067030d509e01d82c8a84b10fc22f5423801a061aa10c43d08b5507e191914aa83b0c8c21e914aa82b128c37553cf850a09f49ddc06924f14b1603492c4a75305ec9d4487d8d4a00e443e473388921cca9b8c78f19751b563228dfe84630cb411886d50f7e4dc29d9c32f030d4916922876c9e9f196c2258f4e865f0cbc0868356a7430304174503b82e240ea2fbc5f70fa14e3e1f4832f27174a6c8ad42df85be1f3a9bac1ab04b615229b8c32d0daa11043e0824ea6d31ddc09e835ca32b1b6c3cb47338e661cb48ca535182ce4a6a8ebc77504560d7214cc29923ad4d361148356a67708a41ae5333842e0d62996c13b06ad4c4602f9414a617156c23c84fea60b08548de530382de369a97dc3e906ad0a563e0829507f908c620d82310eea0d621b6c36d05c50dbe1b782e4848305ac12052ef8e120a2415651878166461a974cb1901922cda973c2310eea0d7296fc21705014a6e06a929a86eb18b43e442df87b20b7c1ba52c1a2aa1f2290ac0d726a145f60df832f22f9034e0699214a56f08bc09d835ca55741b4808836721a54a9e1118280a52309f40348284a49f307c0648bb0a4974a140049280a463196c8b5522d825e04fc01244818c6a1202214c42708522e627a7c8e100de3d3a86ece21180e396486e52199602057c5505215819a0092907c2450609481e8fe918b030d31ae56d8c6b02ae2ec23b0c3310ec11fc63f88036a40327544ec8690a3cf1c2460351e18c5218b45b451d789d615f28e6ce21179946f61978024a32b106c8be919306621a428c3c63903a1455e0978024a1bb323c9dc8c089fbf450c7ef81cea09310a42128bb09f13109c7c44fdf808602e27ecc1cf2286010c9404f89884a307a7b2c33107f93d26239922c9cef006c0c34e7380ca23d2240c4810a3d39be04a829a9cbf196c22587e09cb318948c04e558e661a42694c6371a5138763868e1c9ca31e3c2484e4d8ad64802724c56b24ed38de060915a9c67110c1fe4dcf883a373a717c7070ac2455c710c707279d093e3488793049e0e223c9c7890f261a4270ec0a30561386620e91429c2b088c1424e0f886a4e2a43ec56710f9025e0dd80969c131a9499d48f1894e23c2160c00b058134663bb8d189bff10d49d94cd989ce336268fc63f230d21ce34b8d1e8c2f1a8c30b460d8c1a21ca6a7c0571a9d36fe2068dbe8d3f1a7c9854df9883a4e826f8c41b2735379602a90dc8373016c977410b8372042a6f0c19325d134563248d1499e310c4678478b8cae1e2a650c6311941376e0228e209baf018c7c449e980ea27a25d0c625174100de01b8fd89ba710449dd4dcf8c6e4dc26ddc04b1ec936de03a8f48918f01844634db3887a45b2459c1bb116536b620c81cc9b4f196467148e38d66238a26dc4db25bd35c603b8fde90eb013443a4d55887a0aca694d143039e023c0a04d19865a050ca0e4d15886e1f42684c243252133c6322936899cf193422287dc99c7111c06c81e299b34adc2904cd188860cb40b683a90f1e0e2a1b7d1510fa61f3c2fb836f10bd3326087844b19613316220934c998310ac394831111bd32ee32d844b0fb932d60b68443070d32c68ad810e995b0fc41f08223059532a617e8301011e4e3a652c41b26ea4e6a3c5c7310f161f6a650c4e70ada14925edc06f24f12796025837f2759272e225810e93831cac348495b8f164c0a47ac44b2555238e02282c7046521e603b84c10b763f7a41cc02d0d3636523f9c63509ce4ce23f6c067021a068c0c3469f895e12d4707461786920882302c26706b5166e2b5871c89970d9c0b242638a221c4a10fc06d031503863528878816f02dc070812900d6133468484a10bae022a070c0b70c0a32c407084c7099633143a68cc881f70e2c0d540e19382181407d80a511c632c405b80e119924c1429992fa81c303ec23880e119e238843f940e181f6002402180451f42))))) (q (q (q (ReplayFast.packedGroup 6 0x51665e681ed15f149c61558417087a49c29ced39305554e4609b945927a94d56485890f102a211c0e380df05cd43763bb939098a7307ca6b8c648ee719249ce42ab8ee60f24231830718a61dcc1558b8703ce10dc3248b2b083236b422f8c0908762f8c39480c91bfe242c4879155108e2e841748bed079e4c5486e42ab98a61dcc9aa82ab291210ec9ef845f174a1064aa954898e12104423183072a0a10646d6845f07d2556471b8c15026e4f54a4183570136522410b954eaab330fc60f8c69262a52a46325505882249f471b88fb969a079c5d842aba6aa1044231830718a61dcc19094eb055636b447d8e3718622e8447c915119e2175c61a48fb9762307ca8280c911f50aae20882ab1c6e49f29aacc530ee610e476093df08324d54aabcba52aa7079c5a0554fa55a0aba9aac7731d8210641b1870908c60c1c629832124fa10d4aa795331216210c46e9354a4fb2e640f38b3698a71dcc1e4843d08be106493e877327be3554aab8c3f18a62fb4aa98b40aaaf118c183843d08be10641ff927d0ee63554190955717c6303436a890b22aa2e842f08c08aaaf0aac71b8b37186a554ea1f918285571c24a758b4d183e027c31682890556553a93ed4690ee71dcc93e83192aae10449348419075a554c71b93bf2aa9555e20892690832117c231843908760c1caa98e372aab2e640f68ac2aaa72ec40f68ada8ee710f43b9915317da554420883190832408ca2b8321075a305471b8c3ea2a70ee48a95551959e07e45a04773aa5e1dca71bc7290e120a241b7883b11b64ef407c87508ee71dcc40b83c72a9a0c64384840d08c60c84aa587292a9e0a241cb836f151623e48c14773aa9a1c2421e83ad0ee6118caa58307086a0a24aa795331216210c71b554f85d653dc86f554d956207e4595554b966e07e45614817969a07e456d42ab836a205c15581c6a30f107c8c35549a37230daa81d145189d4e7e21e939ea3a710f478c42b1823e540a145c40905420d1419d91d2813b0a2c04e82b08e9f1b14365874eaa8f02bc0e55337841a4cdc11e5545982a0e5460f45f7880e0dea16fd1510bee0b7a9aac28926a9550e20387c8aa83532ca17416ba53605ac01252258dc24892a9fc57308f2160a2c3c1230b0d54f614484090fdd408e20c9022aa77137c9945539881a1f2aa9bc7390dda09f2a9ad1550f8a0d0645387ef06820ab29aac7290daa1f3c17282e90ea21d3c063856726a954ce384841122aa54cc2f887c8a9ef469437c94f6aa670a2420888a70fde0cec977546d903e20843f78847064e51b4171553197fe32146148325291d54be20c843d2a5b0f1c22f51e78e0e479aa95c6590376464c31c88b309ce462c9c55511844a5442a94c243076632d2a93c53b24ed54961da8388aa47045430c5521835247f26e5c2c90df2372aa8fc01d002e036aa52c3d9064e5294171551d8f1e1f82a8dc43f082e49c2a8cc39706ed545e3f29378aa2b105c1919384aa2718d430c850d0b414d9e2169366aa2302c4164550f866a0e22969c5fd25a55436264808aaa170dac808541b888e0364a0d55098bc21de2993d32704f5541e3b5862502460d2aa82cba118d1497e21d8417063a497a8bcc43922f14f461da841706464f42a81c12316d954062068e20a9ff14ec0ed54fd86360c4c61454fb844a02c416654f98e0e4deaa7bc6730e71466e21e919aa9470c8c21e841724bd49b60ac926c86670ccc1c5543789ce0bc4a1b94a30a9d536e13e94db050553d605f82f5207d53ce190843b22f14efe21d93bea9e312d437554ef8dae1a42924c3e107150cf62b9858485570d0c19e92490555205e2048816a9db109c21a8c849c6f1ca46ff82e90c7a38daa75d46b183e10c461b54e9888a1e3c3f287dca9cf2e941ca8bb0a9cb08d406082faa9c72fd41ca8bfea9c30e5463654df8ed653762f08c7ea9b30ccc68446ff85ee1bfa40bc813102e217c41f94d8a29f090c190843d229d536e01f93fca9b30f6419d82aaa4db10c43c1926d19e11dce190846285db0bb402c42eb8e524382173c2eb07aa0b9a3b7c7730ede3952a6bc56117815356022804306ad1816302835e9cab1cb472a5423a996508c05c54d38d360882a68c4030561533e0048148a99b0d6c0248358a997004c00480b8a993007c00880b4a65b08a499654c789fe4d4c9dc54c58cb603646d384e70e6e12442a794370ad611f2a61c297015213a2a60c31b06322ffaa5fc15902aa2f52a5ec7eb210952ee3578714a7af0a5c9eb54b98426084417e54b788220c6438488d9296b4ab43e254b38ca61f82a58c6b30e2952be19687750ee2093a97bc7c125ed1cd639787350d2152b60bd817700493d963df8f64a957010c022835ca3bf18d48ef46ff812a1bfa739ce7301154d362bd8618827f107409f934ca71719648c4938aa953028c38594a78c464deaa52c235070d528e2b58d70a2af373c20e81bb0c724c5445982c122ae3862a50c7090e5239c2a4fca5914ba0092a4ec6450f0633c42b981590b55526e0dd91890c722972999c763266552669dc92ad29094f0622293c0a92f0d5c35b835aa92b110c1c4538f8cb24e3aa49c41d027e0d7402281c8a91f1ca4a47928f2159524603a8186a91f1c2439490ab234a42b2a46c41105624ab43e553a988864ea2719c32d1c65522e6e98c94a913) (ReplayFast.packedGroup 6 0x9340ff842b080e0c6c229886910d645448aa8e2105be0f2c155939d228a4ed216fc151166e1b545b885cf16da0f0c5d08b40849b0aac0e58c29062653b4a98824d228a31ec9a8844307965412126c2ab03960f2c0a8421da1c2434c2b8853b01122dfa0e5d4590556072c10e94e3228a093417381f306362f342b0870705bd0b9e15581cb043a538c8a2824d28b2538c8a28c7b0e0e15848df8c7f177a0b7c07b80fd05ce1d0c9ec890b111a13fc23c853885cf45141738f012242022426d810f08f243da173d1450ae2022426e8f0885bf0c748a2909d215615c40448ed101e23cd416384dd0509093612681f3080e0c6c5e694d7173109366148bbd18f60c4ca7687290ee508768dc821d0636101c0ff824d29d6072ca2c82df18a60b9c20f82eb06f6388439488f9120a45443fd8cf108a630d4aa282b3026e0cd611192fa85d746fc20f8a5914ba30bc647917b24e2313a173cb6928a60dea16fc21d063607fc12681cb28b20aac8a28b4d130e260ca2982df297a42b41ca92e11682106c11182e70e221c3c6a2953685cf53ec16583eb0efd0b7e10e81ff03964514a298b370636516416f82e70ace03e407f8b6101123c441628e9285cf101c66085ed22b10b7e10e81ff03964514a2c82df0ace1d1c07f880516c10b7e3828703043a07fc0e5914528a6260c4c38981130a09345a68b370cb20c6ca75829d28b20b7c19c841b04460bac173915b24ce0fa41f5932d22ea02ac12042e785ce4b8429d825b20da4aac1b4816f0d390b9e46f80d5031a44ac29a8543222e49e412f825d0ce220e489c42df9306261c5a68b37080e53ac5a08329072a0cd4910940d10d22dc43c182de843b51641558c2906261ca410e8c7b0c521c1c1bd937b28f6103404d8b5727aa312210ec2ab039645145ab8c290e520c4c1268c5b146a28e4a75945905ce1c0c10e94fb297a42b43bf83df07d60b3c055824124ce3fbc12d836720c10b9e31684130e520dd48ac88f90ace03b407f9151108231cc3e782e701120da476f421d855630a43948313049a316c0e5829d28b21c1439283390836088c1d1856701da03fc63980891e263a5c75f854704b6087477b93311d890e8e19c86590c5a104c0da8729031a0bac1d18859104e087446f940d22b63d9c64083e90a5233c41ab811926a9237e828853b00090bae32c82eb22b6499c7be83e901ca0d5c0d18ede8e4b1c141558c2906260934a2c87250ace1d1c07f8c73100b02243788f088e4b316c6248c29146a28e419a940d190233c4485915529be124a19ac72929d6035417583350a8641b4955912b06d205bc970869da32a44ba2a1c18d0a7614d488b907506ce0da480d87cf02ce243c94d87f7004e02143a98d951e250cd693c91c304be1eec33f86732a110bae175853b21a50936a349458839751641558e37291e09340e581f3170e1c2419a8675179a1584894834f8bd215c219ac1f3136e26cca71931529ce3cea0e5c2ab28b238dca47824d29822ffc62d84110e12072c33a8c7b014615849dc8e2f225223e4480857122a222443fb84a319e213fc34e88051902126488a41cba9c64c54624863917fe1c245de824d18b628d451c94c11e760cd485581cb027231fc9ff876b215d072e0e58fab11c60d0c81a43359e7610c419a834f0ace03b407f810f01123a5a1a7d0df262a192446f871f0a860d3c4718517000a0d141a1912d1fa204e49ff434fa986437c31c81cf03960f7c1f1812b069e0c122a1d1291f1615ac07281d51e22411c80c43359e760bbc19a85670a7317a408743358c72437c90a812b22860f9c0e584e7262a06ec19a941911c63f441a18004866b41cc89483670a72548c80c424da9c6530439281f3080e2e1c384824d0cea2f348e685611a1109364db89b321be139c31c84410376090c81d9215298600940b88081049a01e499083f107ea0cd42f083050a32150c30c50df8c7204d4aa3503b82d25362392d4c117fe104438487250cea31ec2b093b91a1338bc89489010dd2090c2b8883f01124b7ca424725a9822ef421b8bff0c9228d451c94e3262a312498a87091e761c942b380ed01f203fc08780891d263c4474b80af0152238c06b80251d7e04ac1a18ea68e4b090c384844106c6237c38f872521be530c18283f107c63424459903aa1bf0b540c692032832437c83654198c72145ca0c94f6a4071c2483990dfa40608f279dce0b21be554c869851729ee3cec06f8f7caaa7159c07f810f01123b7aa7bc4e70c7206ec29c85170c32072c08881352429538ea7181ff03e62c62a71cb5703ce2ef2a47c2ab298254c419281f3170e523c5cc4e37a37238da437c86f19e138de15594c128b254c419281ff080e52f432c916b1c6e5224855867529ee4c5485687292a89522638491e729c64c545f64e3796562d3471b8b36a8b30aac93194592a0a0c4c8dc9488aa0b0aac0a8939d228a4ed493191b90e0e18a42b0948929d61ca4a825459855605449ce9145276a498c22191b924c652241899458a91330a41028ac2a8b353b49a853b598f6081457c539d8556498c8dc82ab298254c419282051562523c5615271826e51049c793b4a2f7101c1ca8ba122f64882155d39d05564dbc93883ad29d652248a283c92aaa516439483130ac218a43839505a6f60dec3a880df079e457aa44c3c924d1)) (q (ReplayFast.packedGroup 6 0x9340e5818929fa106481b42ff85fe31aa2a0c43f22a5113e0178d98871f18dc0e743838832509219bc3ad07720cda16fd51f0b9e1a4210fc0651382022a089c1cb0312044a10ec3b50486016466241138226072c126821d05be498c1e5821f0cae4f043ed908521620e0c7bd80e5249e3b441b492c520c1087e08981cb049a087416f926307960e8c0dd87bd0f1e1e34842821f1ef6037c07280ed249e150c79a86571da242740408089010a4eec2b890610c72139c05483670c32009408a8fee870742c40e586570fb6096c29d854720c2427484a83690ace418a10fc11317b6087c2a0906106ce3fba16fc419270908760e5818905be0e0c089824d03960c9420f9263228a46fc1e5838f0d3a03b492786570fb61f7438f83e9043a4e443e7837b089e1034624469d871e044c93183cb064a09348a2811324c6175c2f48541021e15c42b390d31f0a44bc10f950a871f0c9412691450226498c0e5878d0d3a037c07280ed071e1bc413b85711e010e3e8df91450bd215c47a28f01224202b412e838f090e41b488587cb21ed1a760e5878d0226498c1e58325049a45142f4810f0ae215042b38f8517b6087c9554543936603244f6421f8ce2087a2a0cc5b03e62ec20c0c67103010e8e4db81f314710e0e12681cb083210fca9642ffa97e486217bc7b10501044e0e5844b0cb647f481f824d0706408c05f8cbb03761ef41d194fd29821cb417b841f228a464c1fe82ff02265104656929b0cf21c4a1d1c1cb0f7a093432d80bf0e3e0e0c8118845207e150412d844b23fa06ec1d186ff07060e8c1e5908503961ef4126865b017e1c7c8118845207e150412d844b23fa32ec0dd82ff0d3a107c2a186ef234a522485543a38706072c65d878708960c0c3de824d0cb602fc38f9023108a15048fe9443207e061c0108115021a06241d1878b0e230f048eb46ffa7aa10741b2808f2326090234ed03f089602fc3de919307fa1c4437f4541a6e2072a1eec28907b90e8e0dd853b0a82427430c85610c6e18e43e78c6487071a7418381cb017e1c7c225865b049a06ec3de8383074640fc8fe841f100a464c422929b10b302b409a81c8908b526c2fb8a388707072c225865b049a1ef41c1944323fa201440bc44b26e20c0c0c34805883e06ec089810d056e07223e7cc2f18f6313c8bd8c8e8f97016c47843838d3a0e8c0e542ff87060bfa34ec1cb049a1064a2b83bd070332ec20c94570896196c8fe8381288640fc05f81bb0f7a0bfc1fe86ff056e072418181a4849b1a74392870529c605440e5871104991dce9088e8d01ee3b22388c44b0efe0894388475d8eba03e407f8e8a8ebb3cdc0788ed68e2332ec3c383cb0cb645ac05f903f04b6112c3bf87110f151c964c181ff14691c46042933a8e0b261c0ff8a388d3b0934a8d81ca8ce3006c00a80da8b9f356400f80da8a870f2c14185e9010a411a210c34506863ea21d1d4f506490bfe08983a285bf500c0e5424d849a0bfc0e587bd29c606f465d80bf0cb6112c81f916b23fa059c37f8421077e150c16f8bff03fe2caa2a1d4e30896196c8fe816722d602fc81f825b29ea0d942a181ff130e260c0694543947228d40694365877e08a4042827a85bf1c2420881cb29c602fc81f825b01821c7ca60832505be2d5c59b8b4d1f120a246f7908520c20d941ee42df83fe027c62d82df18511086210927e87471d7419b424d85fe072c21f93df049a2fb4aab8b4106321c2420880bf0cb640fc04f871f22d603041e28c3f08c60c8460a82df851210b49f5424d83960b7c1268cbb05fe0f1423183210cb645ac81f8bdb087e32ec3c389d513b20e8ca3a42df85fe0b7c1e28463064249f414482ab039610fc22f83e1060e1034181854325d22dc458c86470866173c47d832902be54f440f81d68b9f10cc3c7946d0716054c0eb4543878a118c190927d05121c2418381e70c5a027ca46876b09bb17845e842df85fe1c241e2846306420c1c0e5843f197602fc32d903f0ef61c7c8b591fd0182054c16f903f17b61b6c3c384dc85bf1c242068b37169a0a24216832905be0ba42f88843108a229c8aa885125de1f2c1a2837689bb06d438f872b0a860b7c4f789ed09b90b7e21682de8a87287450c84dd8d220e8e3bf83758dde0214116828085ff0544934954d039610fc32d91fd02a640fc06091532aa20bfcaa594f524e50bfe18c8411017e1c7c65d877b05124dc440b8329085a0f7417481b5108a2a2c42895188397072c17f8c8503fe08140f9831b16ea2c145ec83752a92101c8a28c951c4224143fd91bf192e107c5388a7524420e4c32c916b18da45ec9388c5486eb072c17f8c8503e62f641028b0503fe2dd418d91b9181e1c246428325215619d498a8c550cb20f2c8b594e129790bfe17f939506e90bfe17f81cb181e0c6438483751b5a325c31283a309ba0a249f28c3687470f241d144dda916521ca4643a39b5a325c3b1876b290631521bac1cb160a07b45ec952f05ff072c5ba81e703f22f64582843d2746072c5ba81f9160a079c5ec843d27be31546079461063246e460787090c5a30dc144948d0ed6178464b40d781ae0bfa173c40b05cd0bae8dc832485cf189c9b042df85120ca420483dd01be4c22155c1b5036e2c62126cb2b03ce2e1a0e5c2ab049a072c1e59262849b46e415581cb0726) (q (ReplayFast.packedGroup 6 0x178c51c53c19b6234841f383ef08b61144a12831302dd23461f78089021e288c3bf416f9842022455c40ef84ae09a4136919d1a36264446891e3242e03bc0b74c71a3b6018c691416f9a420fd41f7838907ce1ef422d845127ba36c46e293c1284a05bc0448ae90f061754572416f821e31d456f878302de31c2a12c19d1a861fb490dc5a324354f0662b83a1033a4f046a153dd80c639041b48c57074206746a693c18baa1fb2690cdf700c636aa264cdb500c638c2077c25704da09a48ce8d1b01de34842644e5b8e863702690c53527ba14d4690874d1bf534861b484f38e9a396a264c0ef04ae09a4136919d1a36459426491db1a6e0da468e44c98c160fbc3a68db5099232c2077c47107ea0fbc12b826d071209a48ce8d1b22ca1f041fc87bf041e4f0417d80ef284a476c16c8d330dba4cdc3488d210d6614cc8d48d2f09e6349aa12c4710f821efc1078d1705b6370436e93370d2236bc3598533235236f42798db481df08f460c8d17099203bc6da53c187ea0fbc12b826d07124faa68dd16507de0fd46d48dcd1d7635a49e083891bda0da41be887b00b6375468d93eb899a16f40d48f5ca783485c8bf885b1ba94676134825704e223348ce8ddd278236a29f2c7411bb14f063628f611bd61bac34c92cf1ba1491e3a08dd50dba379a8cec8cd04da09a412b827107de0fd44c88dfd1b72467471a806327821dec464836906fa0e246ba88370352220492385a30fda354c6fe83e707de116c228819d15a54f06138825704d209b44668991233a38d49e088e71b714f061388e6704ae36e43e087bd05aa0b649f58e62a66f1f043df820f08de1ae4348519d84e246748bf8e66a33b09c412b826904da467470d846708e236e46fe87c10f7e0fbc1fa820f0ef61b3c1b4838927821a4434986b30d6e39847328757266e398c9f2941985ae151c69553e59b720da4367806b047a20d445887850b4613348e7533785b21bd499b53c19b720da41fc83ef0dba0bf473182d9099a30628cec4711b7237f43e083f90c2a1efc1fd860b07de180c1fa820f0d72131491286911cce0e2436e836905fa398c16c8c18932300fc3e087bf041e467423893c10d721a4436e87490e861d3473889911ca54f0623887c10f7e083c9e086910d7a1b747a693d78e86388a9e0c6b30d6e4f0436287491b794f063a48f611ce946761fc83ef27824f5ca02919d05aa0bec9f2940d8e9a14ec6da53e59ec2239c71e87ad1c8d4676a0293e51bee36ac3a68dfb0a76467468e54058d861b146d853e58f821ef49f293eb8db61ce29f2cf6127ca4fac74094038f5a3a1a9f5c369266a1a648318e10a7cb36c49c88daea7af00fc3e087bf041e11bc35c86910d7a4f5a9eec74d1b694f5e3a48f6109b24b3c2448e750a221d3472b53c1a7821d0c71d53c18e861d2473893911c460a8c9ddc74d1ca54ed671a8e1b0952332a9d1c6990d2e3892230d16708c14e7633284e0a7231a6425392a8a70b10640e4449780c2169424b47f1868e1fc2399c7bd0e654dc68fe810ea6d3112ca3953618c9e10f48fe51d989ce476297cd2f9106914a639485289877160461d535580ca022a923c6d1248d4d461a48fb0a67718d4293438f88320e3a990d457021d4c1600a94cea5f7105481b845e83a318cc0e8526d865249b2974c323082e2eaa96fc4470cb640fc8fe816701a54b5618b8452a55746e4a05527f872a114a937c28924de37fa93ccba10ed64b52938c43703ad453e1d6914e858306ec16046ff885e1bfa81dc3b3207508e61df8238a3c31064a2b4d198c424782397c41d1a31185e01a861681a303449eb42998e5e0a621fbc3f7016e1c0c1f282ce9023018c4084ca9a97232a2935c6512809164e0368592a2df1bb48b7416380c6058a927c07527b9493620e922d260a0d7a0fed24d12ae07f448f524d83d607c448c52198b7a44b2908c6790d0e1c6a901c4110f8d475e1ef838aa39b2ea46788bbea37b17a42eb84a0a32b0f0c9b451758b2a0d6a896c075094144560098009016943863728690a0eb3b4c2538ed4a0e742dc25490c2a0a319cc250503787d20f7c1ac50238036003405c501b822205227bdc20f1ef51f2e10487ca9f0b11c4117c60b0c2a15220a2c415249904ce20d813306b20d7410a8145271d04ce20d80d5019e083c117929b260a04ca719c1bd1c65148e41482bd0a453df691691429ef7084c1654f678c3e187463b4f5980ae23c279dd4ab25013cde38180b69e6b3cd4590830f16393cd618a830b165d3b2608384850a161ad41ae4e938d521ab41ac4e898d564c5a1bcc43124d60de23b9c773242203e40818e889d1b1074982835b06b2083c9164e8b8c72147a2cec20f0b3938de1078e3699cb19cc672400b8016002406d4e77841208045a74e6f8cae397c225847d23f938de108827a9bdf1ac42424d998d9200ca6a2c7bd065a3d62684c201168933060d191fc995b04ec096929a98d7128433f851898a701b4037944696ff10740dd8a59a32646f41fe49c1a2aa4ee247dc41d03761a147378f6491bf21245db48458cba498a41ec63f0b4d20160098e768fb72aa43e7cab910922b823e5c20712691cb600a8009029d1bfe323815f03ad1a769de883d1bfd173e0eb815329490e061c090228a8737fc8cf8e20849b467c3e441cb83e62e92089c113060e) (ReplayFast.packedGroup 6 0xe084826b07ea0fbc1c3805d0f7e1ef41cf933700061e4411d93b50f2e50142d18c611a1b12bc25a8e1098c3017442d8cc280073aa46868003199632bc6c78cbc800734340018c609a1b1efc3de8d751afe35bc6b694050f2e168c24a8361a5b64e42001c3670332000c4608ebb1c69000e3df87bd106a20dc1b092bf000601fc2d1802f0f2e38a2630cdb91aca36c46d781990d324d221cfc05d1d52042413586bd073e36e46578d651b62371425786db1b82318495f88d31ec21e746e14c61833212bc078807f19d200bc6d78741268236d21cfc6bd00ba3aa4084826b073e1b6c7338cdb1afe39042578ebb033220dc8b292bf119a3066078807f1ec234340158e81057a359c6af439f8d7a0174754810904d60fd41f783870dce0e7c1b38ca71aea35bc25788c51831285e90b935690b7128c02e8ccb194e129c9588cbd1946165c414439f8d7a4d7c8b288cd106a478c339826b00ba1f0442d8c19142e0b5418e8715073e344c6658cd30e76333a1cfc6bd00ba0e7c66585b9199d0e7e33986bd03323c9c630839e942f1af49af9165119a09ac02e8a171831344e02e8199095e0e7c9da833910e9318619c8027046530666538d75095e3d846c087991af9285e50b84a3258d285e30583ef1832285c6698e63095e4dc250bc7bd0e52285c6304c199832285e3d18e6b095e337a084c05d05061bb408448d79c5a12a466f4109841e0fd41f7838700ba0a0c35687a70f821efc3058611266e1a4423885c70f621ed4378810904761e447238a17095235b46fa8e250b4a235a50bccb7194e0da42d28a168f23336c72084a91c5108f61b483711ad508ee6578db1095236ba0b7cdab1ad637dc4648e068213182c30884710b8e0fd41f783870f7a28445248a510f06381c6e280ef86ce35fa02ec25704d209b402e80ef02de04248bf823d266e0fd41f783870f461e4411d8df2847b216c253823c84771efc3de87970f461b6c11d410982de03bc02e84a304da09a412b83e707de1ef46898109132234dc7238f5b8cd2116c3f54d37894e34da72dce41094e38a2084c60b0c22171c01f83e707ea1ae44148489259e15fc2cb835b0466461c0848b4b9c0e37146bf81639abe3784740410987ce0fd41ad940507de0e1c69f8dab1ad637dc6a48e0506e216940848163187a047c5a54d3fa80a34fc6b28db11a86370c1b585a5068e30f269fc3691cb635f469f8d6f0d2e0d1c3ab88e910f5396e75d88351162396c2d28e3d1bc2353272dc369256230f43c287671ab934de6b68daf1bea374475d8367032e4be268dc6b91b75344e035816f00ba128c1368269007e182c1f7808b23fa0fbc03583e708b6180c25193292286179c67bd40b29c505be0b7805c98e314cc70b4c178e86394a4c8c991095612c470849919c62129c70b48d18e9a38c242dc7a31c8d08f63d18e2c84771d0c73f40ef80ba05bc07741b98f4639aa0b7c4a3007e411a077c27104ae36e40778e3504d209b46fe8d7511820d9c41a91e31bba37f42288197074103be13482711bba095c6dc826d02de03bc6dc8dfd1aea0d9c1fa83ef070e0fe411d854705fa06e211dcdb91bfa35d41b383f507de0e1c1fc823c82df09c412b8db904da37f402e84a304d20fe41f783f508fa399c1c4836902de08ec11ec2fb037337746fe83e707de06e211dc16f04e2095c6dc826d1bfa0174251847d1cce0da41fa83ef071209a46ee83f907ce151c17e81b988b6114460b416f84d209c46ee82571b7203be16c80ee80bb09c402e81b902de38d20dcc05d04e2467412b8fdd1b7105be02e8271233a45941368dfd04ae36e41348ddd02de35d43df87bd047a34ac16b805b037208ec1be86bd06c633dc733423d84e2095c134826d00ba3774238919d22ca37f46dc87c10c2a0fec3058603041e151c73186cb05b208f442d8369244a399a42dce631bba1acc39f8e6082df017c460836725b238d411d80efa832398a02ed19d242e4594136826904ae346c02e80ef23b61b140b78d6b1a26216c6bf836910f608f46b782d90a8e35ea42dd17f10b635ba0b7c6c526324b2c703917f10b637da077c25700ba467490b8d6501de50146d880610fb103be02e860b07de13349b8405d84ae09a4136919d1a36264446791b300ba1af436280ef2809017612b826904da467468d91650f7e1ef402e816f23b64d7c1b188d118e234863708cf78b8a1e5a638d21722ca4b649af83630f7e1ef42df87970db6216c71d48d1a33a459496c826d11a2347470185471fba37da468d19d22ca4b6490b837d1a6e39f42a3885b1c8105be02e8257233a485c0b787d91b6105be12b826d04d2467468d8991119e46cc07786dd1cb503be1fa83ef04ae09b48bf838908e21f043df820f266e1a446d786b71b8600dc6a185bd0fd90176077917f01de000412b826904da467468d8991119e46cc8b2805d00c631c4468816f05b238ec36d93371c2214ec6bb84c909de3d6c7ab8e3919ee0b1c95e416f80c634841f383ef047a0d8c22d845102de06746a685bf0fd923461fc87bf07de1ef416a82fd047a1b6c1b185bf0f2d017612b826d04d2467468d9217007e0fe41f7820f1b62017468b88d1281a0bf2468d3c11b62348403383e707de116c22888d101161144468805d1a2e019c9ee86712436060a9eec45100ba345c0bb929b0f96)))) (q (q (ReplayFast.packedGroup 6 0x592014c05d0dd20a0c34c84b5005246cc46786eb266a1afca0287911b8236f429987471b6900a600181090052014425a869923ca15fc30992bf11a61bac99a866f1b8608ac3f88d428c27000c084802900a212d434a86130d7a370c01b8d428d7b12d434c87bf0f7a01540b284cb06c6067c6908d4c8d2b1a6425a91e50afe000c084802900a208ac02a81a1099508ae08680490f8218541fd860b0c06083c6d88dc508e211f491285e904560532028c4b50d320fbc1fa877b0d820e2437588cf119a46cc8b292fd1b62370c03a80371a8616f408681a7030d00a625a8699005e1f043df86b70d2a1b0437588cf119a234c8d99165257e479423d92fd0afe13bc3bc822904460d5438d8d431b7a067c014807f19d201449408d168d2b1adc25a86990f8218543df83fb0c16180c107869508e21a4491286bd0dd6233c46991b3257e4794309857f06aa1de234ac79d1c81184e6e28d5f00aa067c26544bf8f8218541fd860b0c0638a4708849588e248921cfc39f092a12bc02b84bf0c26370c3d68dc68c274cdc35e8605a4ae3d8225fc495073e4cdc02e86e90506042400184bf0db61e7499b86bd07ce0fd4309860510ea0afc34a8e7b21fe356a34ac4af0d2a1cec73a4613895e4cdc35e810d034e165c41484d10d9e394c72b86130d2e349c03688108d9f12bc7ee88cd1ec21d0473d44bf873e125425793370d7a042425f94031d021a567f08f60897f12bc98d4495873e01743748283021232bc24a87ad19bd1256031933700ba335c34b84bf105215fc2cb8ca3068e125466d837d0eae23a225fc0630946134447e8cc719b61d0436d8cd2892b1b6c24a439fa66e01743748283073e330c36e8495901a334a1cfc05d0dd20a0c08493370f220e7c6d88e3900aa1a5439d8e3b0db6390447e84a31052165c2ca8d4d119638f21cfd3370d7211bc3e0861507f6182c301820f244a1b741cf8e7d0e7609421cfd3370dba0e7c7388dc10d2a015447e84a31052346c2ca8d5b119639ea1cfc4770e761d044638e4f097e20a468d85951aae232c73a410980ba04246fa9337092a37dc36b86dd05060e7c6fe4495821237d499b84950dda37f224ac1091bea4cdc02e8cb71b56015437484af05061af43c88e01118a16e2084cdab021237dc24a8dfd00ba32dc02a88f0892b017465b81091bee12a46d5826b1b9a1b3c36984948d9f37346d5816f092b4bb4701416f8f821ef439c82d511cd04263e087bf041e11c40848dfd0d5a53ba084cdab041e000c02e8cb700aa042470384710dd20a0c0b786dd073f380c39d87911c0105be34c86cf00ba32dc2338055041a1f043df87bd041e1a4435986b71c0238148a08757119e233443b91650dea08fc70182d50e71042623887c10c2a1efc1fd860b0c061ef423e85c50dc2489425187970d261bbc1b181651bf9000e02e87bf07de1ef41fa8387021209ac0018cb71b5637f46b586c502de381c1cf885b1bea3d3424a823b1bed12563628055119a234c8b29217257e21ec24a81590995216e99b86db1c0601341358dfd0e8237ec39d8d8b1c010e7e25a84af1bea37dc370933682df01740018cb71b5601546b5810904d637f41f383f5259620dc8b292bf119a05bc1cf84a3096a12bc6fa8df71a3621d48ba8828873f21cc7028d671a9200ac838416f821209ac0018dfd057e05bc3a38e0082df042413580031bfa36ac6b592cb106246cc02e8cb7057e0af47008cef005205bc257839f1bed05be3bd816f073f306439d8e02805300a434a895e80070424135805d0f821efc10780030ef60e7c42d8db91aea015497e8199106220dc95f8c711c36119c017807f276a12cc2388e4b11e60ce469b8d3f044e31843484d3f8d9e08349fe82331cca1a4c35987571cc221dc37a85331cc534de0228cff01ba344e29a8d2a98e309ac6dc81990ef64cdc6308875067223ca630c26b057a33fc06e80f51a56392c29a853b0dcd216e084800310b61e44630873b1b7931863c8839f00aa4bf441b92bf0e7635e40cc88f3067231842658e1e98c31e4443a82bd01e2340a463cdb51b5e36c46968dbc90b7000c084839f07ea0fbc1c386c10f22216c6de8d651b821a543a38053033231c437588cd11a6485c95f88c709963182638c4b5095e318660c8db090b71e44360805506fa4594466885b1af635e42dc8747096a12bc60c8d6e8f231f043c8485b80aa0df48b288cd106e4afc360819911e60ce442d88fd00fe03c42dc8693004e08cc15f82bd1a05216e0cc88f3067201541be8837257e132c25184b7095e216c60c8e231052346c2ca8d5b1bc239ea60cc6dd266e31c242dc77b0c1618442e38e11105215fc2cb85951a7d0e7e135805d199632bc65386c5073e203466986dd198623242d2885a901b1f0439d8ccf0f230afca58439fa5964594466805d0f821efc1079337197a20349c884b11986331c23886910d66333c39d81638a66334a001c10904d60fd41f7838700ba1efc3de800302c608ec66d41638f7e1ef40b18dc504771b8411d416380aa0e7c35e86e11cce35fc75d8199106e459495f88cd099638a460c84a31052165c2ca8162899712d4827439f80aa11c43e087bf0f7a083c99b86910d260e7c3c8823b099635fa3c8c7bf0f7a1e421cfc7bf0f7a0e7c3c8c23b1ccd0e7e3df87bd096a38a411dc5bb0f2d) (q (ReplayFast.packedGroup 6 0x174026800304a6096410780f50d6600a40b180e70e92393c29a8d2e82c7378c6ec873b0a66379a080c7491c9d0176026800304a6096402e874702023772084c7570fe10176026800304a6017435981011bc5017602e802b0006094c10780f50e9a375207ac7c10f7e11c4870405d8056000c12c87c10f7e083c71a8e6108e21b943598690809b00ac001825304b201743e087bf041e332c6598cc308e21b9434886b30e92333a015c05d0056000c12c8ccb04a632cc02680f5119a485c36187c10e92333c359871302c613bc65e91a926ad03d695493910d26058c65e40dd8b7e0372026c00304b201740158ccb091e095412983e707ea128c2539237197a331c41485950b2e0d6c026402b8056000c1298259005100ae00182530f821efc36184af005611bc35c924100a21f042dc808d01ea1d0c72982631ce103d63e08de304c63762046c74d0e82379a015c4af00060954129808d005637346fa8e0501ea08a41119391005e233c8d98d7709de03cc0738cef25023472015c05711e200aa07ac6b70f7e1de42bf9391234e0422015c08d1c4a00ac0c6819f0332352c6b68599105900ae0468e250006094c6e884af0d86015c3ec8883100601fc0788749005633cc70f8d4b06aa238a06ec7bf0f7a1b8c1c28796811b12bc36180570c09000e046800304ce36a402e80fd195d023606e800304ce017404683c10372089c65e80f5246e013466340f5811a017406e80f5119a06e46618063142d089e046805d0006099c65980dd01ea23348b291db193e06e4661806325b2334c11386db19b64b2c653806d0796233c8d98699094e204408687b3194600dc66b422780ba4cdc4788cbc8373023402e800304ce32cc06e80f5119a45948ed8c9f0a8e023402e8cd30006099c659874301b900de253803682c71f043a68749198e098c66740f5811a017407a8cbd0d72000c1338cb301ba1b143e081630b72333c3a687130a22331a0b1c08d00ba03d465e800304ce32cc06e84a30e9a1d246638d0f199d03d602e800304ce023465980dd0d8a1a649c886eb198612c43a18163198d023606e808d01ea12bc02a923882131a6425a91e481eb0374001826701ea4cdc08483c100990426084874d248d04266ec8e310dba305a07ac003011a20c48d980dd04ce042407a84b702df12d470b40f581ea37443a68e1681eb00bc6bb85611bb238c43a180e701ea394a084c0030f6602348b288cd01ba1b1413393a329e23744708853327ad023602a80dd0006099c04684b7096a12bc1e081091ba201346ec4109a3b64b64084804d1c2214cc711404d809a21d2084ce531c6203d62a38d26809b01341fc83e701e90236001826701ba023407e86c500aa37440178699021237ac3758699119e234c8d992bf23ca00dc265857f1a8e06340248351029a04340ca8d6882131a643df83530d6e1de42bf9365234e4cd2046c0dd0006099c3e0861507f6182c301820f08de1ae4084808d02de48946f688731bd61ebc6f9416f811a37549a18deb0d721efc1a988d4811b4cdc02a88cd242e02346f386dd26ae3752046d3e5119a02340788cec811b1ae40468fdd1ba9042602a80dd25b204249dd810901ba4cdc00186db01e613cc0b7874910e606e411388e30e9a33ea113c74d1c9d06e635c87c106a6088c73a8d0b0a3a1c6a0b7c0dd00aa042446293370dba2342084c05525b203748ed933702122334079816f0dba06e429d8d228373037402a88c5021105be35c8d07011a3f7471d410980aa4b6499b804d01ba000c137874902121b6c6c58e7082131d2402a92d923b64cdc35c87c102de1b74084826304a105be99b86e71a5a39c2084c873266e013437391dd0a76165469a40f5a682362c16740dd80ba000c133826f199600a607e8ddc800701741f783f500060424014839f02de0a0c6dc81b90712399c06e8e35044e013411684bf01ea354a116c2bd0b89089e23881b91cce0da43e086150f7e180c3de820f1c3608b411382bf057a0c743488e610a4e33fc36e84f91836398c3948c66845b01d473387bf097e354c46580f51cca0034114822d0ef217842e68186897f04342de81a7292103d60cf88cb11e6399419c93fc81bb0424014816f1b720e7c02e81b91cce4bf441b92bf00aa123c06e8e1b276a00bc25f40dd82de00a41cf810900ba0a0c6dc81b9091e4cdc3738613057a33fc07a80dd1c9614ec69546139cce21d419c81a111e517160788cfe897f068403f416f8dda083c356816504d60e7c08487c10f7e4cdc348816f0f6a391a0b7c3ef07ea12fc25487a7071205bc3788a1106d21ed46e3416f9b8a37b41fc83ef0de205bc17e8e7d05b2279a25fc7b51c590e7e014805d19961ed466f41658f821efc23894ee80530424001805d0dd20a0c1cf8029195e32f49448cc302ca016c64f880d0a8e334a115c045057a4a020b2c05d2512330c36287bf0f7a0594466916506fa4d7c66d83631a41059602e9289198601d434c86c50b7a059466d88fd094620348e78cd282cb505423e4029873e017437482830052015c47884af0d8608ac028c4af00ae2312014c39f00ba1ba414181090006083c0148daf1c22015402892fd22ca233425f84b71c2e14cc711873b02c912fe362822b8b7205963c88e1e80a338443df87bd1c5212fc2e286e108fa1a4c3cb84a306c6) (ReplayFast.packedGroup 6 0x234419a89d9149a18a49dc88ff11320cf617b85e10bae2994535847906790cd64658a4d08ea281c22682f700460064008846f003e527c3828dcf27aa04dc532833508f2212c15e8fa491a308144a548cb88ea281c2268705040a4c544a544f38ae649e223ac2051296178453282051296175c53585730c4a0bdc93c43a38bd2293214fc3a320e63b6214dc3a31f65053e19089ee828f0f1c14f89ef0536070c23a84f30cf200444ec82f70d0e008c38a830d0e123e9c0a785e1028d13ce20b847503ce13ca23ac62d053e27bc14d8a0708160bdc239846f060e044c3f28a7503f2079c394894b136e0dec6aa8a5d14d61b54485881522aa071c3e48ba101361c0c99d8a64853f0a7c53a82a18fca044a14fc1130536281c20581b505ee1a1c33c8011064211d450e832908620f1c42b871513b208cc31691830e1223e4481885f0ff2071c150829f206111d6190843b0cf200441d6824308b6215c1f0823307121e8413e429b882a070c0da8687003e07e40f3894b136e40940de843d233635544f78307064629ac4ec94c90536103c04f828908ea1ef46a283fd143a0c9c384842d261111d6340868713de29d439c8729086a191468391a324dd0d468dc89ee85ef23a408c82f712960d445328123140e386431c820503da28e447989b686a3046417b894b033a232c374846f08ea18dc2ee85a1149a1ecc3d6835091970bdc4a588cb0246235453248cb9196261c17b894b0232281c0f688d1136e18e44798205147123ce008801f08320724a0e80b891ab004417b801911aa177404548d591aa23a6465898691ab0bdc4a5846f11aa29940918a070782066c0ce88d31da6160476e48d583760bdc4a5811908e2008c00c847308de11d431b85dd0b9a168452687b30f6201f49da8ed90c32064c75986590305234e3d887b31db1234617b894b023208148a184191471232e17b81f912950fce20a83f2918f112c159485b8f6a42fa2efce210e0e240444884fe874741d425784b521650bde1e582f6866b0f0c50342f78bbe28e408c86790d1617a42f08a4d14ca0bdc0d4885b143a0cd419c8127072a261c3bc876b118e381423c83a30cb2526a19ac011003e281c1d18705083a386498a93d50bfa02e419a91fc90b7177ca3483a285ef177c08c81b305ee05b41d142f785ee27bc08c8023003246e4a2f42f7823206cc2f08a650bbe28e434080190022007c16a83a302da28748e1870510b6231c503931527aa02e411182f706b9231e33c868b08de0ce41ca876b0ef242ea42dc5e114ca17a452685df147219e4238868b08f2160452e9315140e1de41ca8edd0952431a2efc119002211bc00f885b130e044c2eb85e107921f943d187ad14d6299453a8627024e281c0f381c5082a0fcc1ae89b7143a466c2ef87830b0233d479e48c5a71626da42dc1190832450c31c86050d0e19e438985fd0c06526c6d68a6508de17a452684790ab21f0e2b890f08f23101c9d545dfa6d229d4678890b22aa124c3e18987262a18122e2c40d231e2e821f9c32d074a0d6a0fec791134a07ec48f41eb887a4dda0f4c55d148505262e2918903d206ec0de81fd0bb211bc71581bb037a008c00881491ac216044d6897b03ca250a0f4c46f0b8a462471584711c8a0f940dd83ed037a07ac0f481ad035e337422f84a90406179408741e988de38ac1f281bb07e606f423a835b1ac216841dd858112f628bc0f489ac83d717148c4846f1c5606ec0de84750bbe35842d0858112f626b40f585e714c9177e2378e2b08e239140dd83ed004600440d681a7029e33742ef84a926e11716238846f07ea0fbc1f380031c8e216c43b85c5035a069c46b85e926e117160018da508de38b423a8d630b42171243bc35f035e0d6242dc46f1c5a000c1f383f50046004442d857f0b02358c943814c90b7000c6d287bd10b617742e68877110624dc5288a4913f20d14705926d076a2842441c4711c8e11bc00c80110116235a43bc00307ce0fd4943485b80060f9c1fa885b250e27fa42dc0031b4a008c0088339069205346b1482d88e611d47418e850c3120364b3898d19e225fa1c1c957070626f2401c6870cf211cc237851f0a420b1438a47f1a3e6197a3c8c791126a07944b6479183de07a448c46fd931a255c4bf87d512cd1bd652186870cf211cc23a87130e0e029473c86188dcf07b410289a48dc3247c0f9893480670064008925300651b5e36b80f101fa3cba36bcecb01ee3a42369c0df01ca3a4218ec1bb0c660c72367c7070e12274235ec0190022022a35cc43d22691ade18c89d88d5b10ec91a4695a5d2470a349c1ff03e6255a337c799017d184e2fe914283fb07f48e44461854a11821ced30f23d20e72302c70714b917162c0834913fd16e63838a5686a311c4237835089e750844db44bf8c62504a23fc64b1e910e7e325861886ab459c9874353896a51221a8d0c9217e129c86c431d8f7a19348c4426f8b0211fa133c6f90dfa0c02029c053005a066403f426388221c2431087c884ab1064694423b806a202a101cd01040508b602b9356844f485c3618d4e837300bc0d08d9482c7058c25684a91c2d058e66384a51979039e6868cc3094e32f202ed237198e12bc718402b932200aa026ce350057386c2528e4a80531efc3de823a800700a4015800304a6375407e804c8053))) (q (ReplayFast.packedGroup 6 0x19e438d800308e211bc3678e391b36387c73c87b50f6e1eb47308e011cea18361a28e088b7300ac7c2447f805611c4239847f0cc619a42a4423f87f208fa23fc02b08e211cc23f866525c914de25584b71dc1058e0b18e31198612cc708447f8bce11fc2ec85e30cf21a2c33086bd02921ec43d987790a6e1054990453788e211bc07391890d3e39a223fc02b08fd147e3128573024649e2264c44323f905260a4882c897f434c228909c88eb179c09e43378bc604f218ec20112310be621e81bd00461a2c4628291066e0ff214fc24d27b107f63f1866a805700ac23a81fd053e0c7417c41fd8056112c32d81fd004600648fe84c9053d07f625f81fd00561f5c28f8667053d147e3de9189014a1b3c239846f0a3e19a414f44bf83fa125e34386790e2911d625f849703fa00ac34386790e2a53243de847308de080c09e864d0a6e11d48c485270d9e029223ac66508e914de011801926c213262f38816897f1f94015449788c200aa0fec02b03fa118618e829e85f3179c34941fd805607f417c87e72a350e863d4845e85f30be44b682050bce246217cc5e705ef07fc0fc893485eb0c8c70a41fd827a080c01540338e2a147a015c02b0d021a1c39c853705aa19e423884730d6e192c31884bf0a961c0c17c82f5016e462438a829d0066040c001847108de37546c38dd110fa36a2019c00308e211bc6da84c91c2e38c400286d100721a9467c402b8d021a1c39c8537117a1c7c23884730056192c2a582f905ea00cc00c80110bce178c045810f0ace0bda019c0330182008c00c80110f6a0e8425185e70ba21ee43d38183011609ec9fb8003231218cc37e846303f90e862f1810e847f000c165402b8a6e1a043438739005604f445e853909e500ae09e86870cf21c4c29b856308c21bd43f585370d0e1a0439c846f0f461eb43db802b21de11bc34386790e2643c41908749210d00ae22685370d0e19e438986810e7211c40159105220e0c843a4908e805711bc23885370c1a00ac253911f219644743ab86870cf21c4c29b91190d021ce445e82d508e2008c00c8473047e419c17c824311ee49ac2dc818b0b4a402211fc6cd00460064031823f06d220d441b91e3116222041d08785092e06342d1818320111bd6238846f21ee442c253912088c314dc34086870e720b54238846f0f4e1ed487b910b225e44a425486cd1e02099413b827120da4274002806308c208fa29bc6810d0e1ce429b86b70ade15b48dc86650cd21a1c33c847108de007c38986f511a246241f783e70006235407387b90bce117ca2e8fdf0d271a4c0fe896c91ab006400885e70115234634386790e26029467e936f0d9d1ade09e86810d0e1ce48dc88d10d6e212c27940e781ce4ed2468c6810d0e1ce48dc83830279232e32086431379231600183f907ce0c7c16548bd88e211cc32c80d90a95216e0fa89bc90971064812438384120e0a401c6b702791f0e8dc86b7840207d44ab46058832116a14fc13d0407008c00c82030c0a196c22586b70fca0a7a382c4071c411ade10187ca8d1f0ed49fb4605840613ce0fa8207123d0e0e0fa89a4867b26c44d684f313350cd621f8334840717a43de865d0cae0cf423a8571028e1f3432e82030fca0f240fa8201070511d632b8471003211cc00f922b0a910cf62f4903f074614ec19e85690cae112ca9082f708ea0804104897127c6288a23ac7e50412288a1d1c0bf0f46397a17bc47108de0bdc9cc84a706a312bc771433d8f6a1e9c65d43358fca4f8a17bc47108de43941a99104853f205c8fe429b912222f20a7c44b0605051e0dd8639231104f609e8a39028e261c14d8dad14ca1a1c33c868b053e29748d89315228a026c503877913b21adc38a876b0e1252dc8538289029d0a7e09e8a39028e261c14d8dad14ca1a1c33c846f09de1c1c2b08713053e128c23c87c2853f0e8c14dc113053e0a6c503813d1472051c4c384190d0e1a0433c802300221a2c3f2845514ea103419a82f7228605342ee833d0c0a1c248a29200867b293409e8a39028e261c20c81cf129606ec34780230032004419e8a5d1006145c04581ed00fa333c462433d860e04f451c855923f21ca40a742f7940e04f451c8147130e0bdc34386790046004431c86370e261814532814d0ed63f5219ac13d14720a7c14d8147130e106433c868b0ec61de431b81cf01360c8c19089d913de0a24a5b429f8536281c4a5813d1472051c4c3841922f228741948397053e1f9453a950724da29942e68a6a853f04f49398a38853704f451c8147130e373c5328625077a252c20c829b0fca29d40f689b7087a116c183829f228a18e44ec880308221c242aa91590e520d4214fc13d14720ef40a389870832252c0f689b7087a116c01180190022007ca4f813d14720c8c19089d9109227ba14dc13d1472051c4c3841903d607b44db41af888605b497f413d889a1c144688475140e373c5328625080e04f401180190022007c98a949f0f8e23fc44c833d074504f6468833508a211d450380230032004400f829b1196527c2f482f7149a04f41e187b51f6d04f6237813d035e299423c885a8537114423a8a0705ee11c423785e9149a212c14d81af053d0a6e17b884b078611c4237829a909711c423781b1035a3eb47d984a71f5d0cd646885e9066a232c52e43358ec6) (q (ReplayFast.packedGroup 6 0xda46c080530186391c24f807081874b8c46b40719b02371c02780031b4a00b410583f90c160fbc0388d3b03c603a472e85331cfe0c1417089e1171a30740ad80c3000d062e70583f90c160fbc1fa8611031637cc1f8806500d201ac0338d3b05f6371c7238d81070e0b5c1b383371d0e171c2d28c1c87e3382c1f783f507e211bc23087a704ca0e22237c0031b4a0d143d88e8488c30fc40018e0b07ce0fd43d8835900221e9c74387c107ea1844132916f13e2371a22ec0031b4a0d143ce8e8487e339ac22e917f1c8e382c0c58df307e211ba22ece6b00063694705818b07ce0fbc22e83f51d0e1eec9678e2d08c211c41c584751c12391c23fc6e5243111d60d480031b4a0ce41a18d63007a166478e4471a59e38b40018da51be60fe43df83e708ea358c01e81ad0b3211c419c8779029a1abc0868e7905963604152836b17de0e6c5534471800636946f983f907de11c223ac0031b4a37cc1fc83ef068611c67048e470356471c237c74d1cb91186001818b04f90fc61f88827119e4e443a48e2d054639e21f8c0031b4a48249948d628707182c1f79370866f000c3d393ce863b39fc17cc73b1cf1062e17c82771cd609746e3818b1c16000c6d283ef07ea4ca46b19209104a459475d8d810352411c00680411c5a129c723917f0b7a0e240c342f984ee39ac12e8dc70316382c0018da507ce0fd400a8009010201ac0338e471b02129c4608e2d10624b8c41383592412358c17bc5970299062e0c582f704ee39aa17bce0b0006369434d86c50dd6233c466882722ca482475d8d631b02080e01e80670346022a0c5c25d1b8d058e3d38e86827b0044319864b019e04f41f783e723fa22cc8ae9142827b00442b684e70c6606ec3258619027a02bc94d81478222462c1ef9142827b18cc0dd85250a422794825402b87e20f8c1ab40239f223a6c0c78eaa803f003495a4011828e04f4104801080332264447401182c6007c2308a3f003e00440118019028e04f4a3483828047175c0084019803e283c3e68681004600643458a330f2e19143c18cf1121624448aa8823112600ac1c189a5031604f437f815f01da4074334900e8057058c101813d0056188432f402b803e00ac23885550abe1c6451442038022007c9f685db13ee2e845174163803e00444b6820108e9051e2f3801182c604f410186330376007c17b89350dce193c8c485e302c604f400f80190022022c0a38a2285ef058c09e82030c6606ec00f801900220814370864f23120bdc0458937028f051c334888285ef058c19b4203803e080c4b682051231080e00f82f682c7007c3e5414788e211bc0b1401f88fe04f418e84f3063a007c23f813d028e081c8a282030ad2254423f813d0c8224f400f84170d0e19e438987070a4e0be44944527862610d49c6431d803e105c24b831d08fe200a18ec47f027a080c00f914500560c740f4852708fe04f4465856903ea216c4d48995062610d439493828a4f007c27cc417092f0c8c8cd42f985f2215a06dc43901b511ce1d291ec867b19046ff431d803e105c812801f0d02006434a41e988760c7c8d04149882e409200fc01f03d211fc09e8147840e0c7206dc3a525fd00ce1908604803f007c019847f03d211cc0a481470ad619442f5401f803e0c8423981e908fe04f41018207127a24944a18951295224a200fc419067a11cc20c81e900460064008801f0d3e4e140a683bd028a116c21e80da88e707a431b81bb0292462423f813d0cb213ca19ec02b08e2007ca1c8fde83d300cc23f834f03d236b420c814908fe04f498a8639028e450c08c86590ca218840fa833c854f10d493741e98066125ca6481e90aaa11fc09e802b08e20064237801f040617a42b894070bfa186ca1c85d701b645ac153865f116e4544100880c854f190431f8a6e83d30f1421d83210c0a11fc3e1813c817b4e241314033817a1a1c33c847308de00cc015847124e903ce20c8baa817b11fc09e82a7017a158c0f440bd878e11bc367921121e211c48838527054e004400f84f904ca097c77d9099095203cc7a080bd0832116c21e810e89f31b3c908846f21e216e400286a50056448c23891070a4e41a403184f904ee426496c8831104e4d143068f4089f311bc367921121e211c488382a709f116e6367921108e2441c23790f10a4e0a9c13884f99df612a427c45278d0e19e438d86cf054e11c4237910721e2446425384f994862734008801f01724a62153c6870cf211c4008846f003e149c38b869309c616e4002826901721b34153873b0e7e425a153c02b1e86426c15384f88d9b00ac89191190e86426227cc02b08de43cc008801f13a213e405c8f428c1b4af42a645b988de11c434986870cf21c5c29386cf0b72441c87891190f6e1eb4866860d22491af621d91ac8b731a1c33c87170b711ade3858e0e8d271ed434386790e2e149c2dcc6cf2251149e23f85690279052630586030a4e1ed43d881488a4f1a4c301847308de16e424b852729920f9c30583ef0c0611fc09e8471003211bc8a1932901ce4dc40d38207126d16e635b85b900061a1c33c847108de137c38a8ccf1c72366c70f8e611cf21a943db81b91c011ade2dc86930ad611cc23786930c061c0c29394c907ce006435b932922851ade237847101ce1c244e6469f8022007c05c46938d0e) (ReplayFast.packedGroup 6 0xb40288243009e014c12d8051009e18541f3860b07de1ef47ad854a80ef010424340538dd21eb41fa8d710b760fbc3729219071606ac03b821101ea0e4435886e900060fe41f787bd237a17441be8285238e022c01d80528723000c3de86bb237a17441be923b05090df619087ea83bf00441fd83ef011e45740ef407f8dd201fa19bd1d524110cbe72b8dfb1ae637846a8431d9c7a0d146fb42a586d63592125c7090e0e2fa2105cdf5068a3892016c02d0f6a013a0b0c0031b9a361c1a28dea81f7000c07d8d891b420d1c6a040fba4660d141a48d48805b0144016807f01f605840088d5300060fd41f38357180637746fe860b07de180c22d914308a2067459d8ac9038a021467f80eb03ce34ac5cf808f048247f20b0c07f000609f40d6803d00d2022a07dc0031b2e37f403f827d00d20d0c6a981ad0006365c1a193251aa501fe0018284805b000c028804f04960a0430583ef005a4dc46fe8ccb005a058403f8e1b0966082c725407f87de0fd41058e4b01d234ac43c82ef01f500b623f80730422000c6cb8ccb005a37f471a805702c20a940c6807f0ffe209c98787ad1cc90a966fe816119960c7415241618006365c665802d0f7a058433487ad0fd639940d0844d068a4c8c987431d80060f9c1fa832f063a167c1ac82f780960bda18ec0031b2e37f41f383f506ae0c72197c0031b2e37f41f3832f021a0c764bb8d52854b00446658e3500ae000c6cb860b07de386c073844f1aa604340788cff008600940478cb08497014412582a504ba000c6cb8dfd1b72484c006803d0082354c70d8d25104a459418e942d0b7e399c1be806300b638d49f58d2a863b36e41f783f506c60e2443d847d1c690be63d18388854b000c6cb80511bfa013c1f383f51aea0a9419c835906ae167c70d825d0d4a00e46dc805f044220948b2837d0f32399a152c24b0006365c0288dfd054a0d141a18e651aa600f4045803d002a16640a642a58496014412e8d751bfa0fbc1fa83871b7209d61b38197158d092e0d48051009e092c30583ef26e2159c725424b8496000c6cb8dfd07ce182c1f783f50f5a06a48bf88771cca35d48fe8e67071614d41a2836b1a5607545ce424b8006365c6fe83e707de0fd471a87ad035221dc73287a30bae35d41a28e67071616941b58c3c8417039468941e38c160fbc658416f82de12dc2588cbc82df05bc663418b80061a6c34b8da082c72704435404d932201320b0c05d1c96332c2568e34820337746ec84ab1ba9030e69384ab1a4502366dc8db1095636d2038c307011a0402029c00307f218541f386030a423272028c7b7009f030c02787a900a6391c0388cdf095e000c6d2869b00a24aa2038ce87009e01c40b1826102c1058e139804e82c3014c7238dc700ce013c0d880031b4a37cc0b181611c5a50bc6889331255d058603381b10006369434d92cf1d0a21cc40888cf021a209c0b08d6282c7014c72384a7095638b472e82a30e9239e2038ce8700a6391c02780031b4a0fe41f3860b07de0fd43088d810b8e16940388dc7072223241b884a7095638b472e8273054637cc1658e79054a2fca038c261009d014e02780530f7239aa029c04f00a601c472e84b70316337a038c0710a6639fc0b187c10e763d4c73c41638a220be2029c60b07de014c9b841618006369430b87b31d09014e03880531d0e013c0018da5243219cc3d98dbb1d0a358c43991d50c2d01c630583ef02c601c429a8cb080e301c4061c0c31cd501c672e80710e9a37ca038ce5d00e2337c02782751cd603a469d87410a8e39fa038c04f00e239ac0b08e5d03171d341398df282c3058402741639c5a013c0618e6b096a12c466f8e5d02c314cc73f82730e8637ca061c7b9009d01c613c804e80a71ea4027ce0b0316337c02980c31cd6013c03880031b4a1a6c01684af2552233c41381e2809f000c6d280c31cd61a6c029804f1c16062c66f8e870d82082c0b18e47095e20e4954818d0332067c4668d811ac6485c08681611b39082e061800303160a020b1c0c30f7639ac029818b0006084407a81ab0d5e0a14178831c8187058c0088e0b000636940c58cdf005a1f041fa86110f623a14987882522ca4bf46e3821122dd014e02980c31c8e35c437283ef07ea486460940c38022014c108818b1c16000c6d287c107f21efc1f383f5018639ac36c86910d521aac3538e9304be3a1446b8e791be60b2c1a282a517cd078e22e82208187000c6d2818b19be382c0d0883880a70d8c70580031b4a062c66f802d07de0fd46e38389070e11f40f1404f9c16000c6d2818b19be00b41f783f5009e0d8c02980c31b8e0e1c03a81e39c8e21ec4188827261e3a143cd845d29a639aa061c247009d014e1f783f5071201cc1c5404f9c16062c66f87c10f7e182c308804f00ee01cc7238d810332014c74385c706d6169462e824b11ae12bc6ac86ab1cd5014e03b8e4719be000c6d287c10f7e1b8c6ac86ef107239aa027c04f1d0e014c038c0291c8d014e6e386d1009e3a1c70580031b4a062c66f802d0f7e1ef43ce8e85261e20948b28dd72632360403685bf1a761e5c17086db1cfd013e6e3804f1c16000c6d2818b19be00b41b4837d1062209c9878e8500a601d472380c320c5014e70580031b4a062c66f802d1b8e013c1be8831104e4c3c7428837257e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x254a349c68b03ce1a46384898e8d171c244ac46878e121ca489e4681884a109c4ef46798422003c00b820f264e300a0a7c7e3029d166e3c1859a8c23184433c8fc309663ee233cc4a9095a3eea308ce9f1d3a1294750460d92b2028c4b945c783e6079c4b445bf801e007405a9313017116e638489c28b43026c5ad91b11271166e19495188b330214112827a8b27164c7588ff5033e3e5a2c9c5931d4206647d845938326064476b454b8ca212642cd4521865a0ea41ad44f38c4a202224fc44722d911fe22383f083fb19340fe447586124882238c58502323862237c43b0642452a019c43b006511862aa91b688bb192c2b6866a87f310643198fe507f2450a228c65901cf456ca2180e680670f1c019444f8036005417843fba85a003482343f9a6c20e1c6d943f58c9a1f9c21f87dc87e3193c8b6801123f90f76398872b00990e761b5836720bd0e467f683691fc5015634c8055267a132a1c3c08f008600421c1d15b07be073a046c67d07560cb433f867301190cde3c78ce6865f1be436e804c827b15b40dd84e70c9618c42f185d10bce00a409e861922da1c7493381150886524218ec5730c7e16a2008c01122b90956008825485f3004496f42f780223df2178c0111d190a96008924c826700440994275802232b2137c01114b1093e0088b7e84830044916423d802252b20b5c01102d508ee008824084630044a26422f802252ba116c0110e69082e0088e5483c700443b741df8022455a0dcc0110f15069e008943a83170044948416f80221dfa0a0c011271d0406008921481f7004494d40d38022034a07ac0110e6503be008823081cf004469440dd802232a2061c01112b50236008824e80ff00443c940718022505a029c011028101460088592809f0044928404d80221a42012c011004900b6020806b098a128491387f3091100a60278051005a014c03887ad011a062c01486690dd2000c1f787bd07ea0a043d185710fd60e24277844d018601340738d891c0a35246fa80350c2e46ac137404d8dd2000c14080290cd21e8c3de87eb089a030c1fa83ef07120f9c1ac860b040606b499491fd009a01ac06e807f063a129c10540e780060fd41f383590c0618442d080fb01ce35046a18d5d1a9600e41b4839c81cf000c0ce932b1b0636346d083691875030e0018e071b46396c03593290202357a046c04f00a200b40298071005219a41f3860b07de180c0468041208e1e8c8fe913b039e49a40d68081018601345a5408d80060144016805328b5013611e82a51b5500a637480030c2a182c1f783f5009a00a423e921907121b742a793eb050100a63d6804d07de0fd41c38029011a36ac6e28db51aca12dc1b58caf00d6030a046c04d07de0fd41c380290dd202340b7806b018608f40778e068187000c1fa83e706b2182c1f791fd070e180c06181ad228603ec59c81e71739030e00183f507ce0d6430583ef23fa0e1c06e932901f5023600183f507ce0d641f783870052182c8fe80c3011a08f406e80fb0096165c0a6801526520a0206ecac703da2e72046c00307ea0f9c1ac8e071afe023413a40c380060174140408d8006381c6d183451d01017603585e1237a19cc913404d8dd2000c046805d009a010496787a3208e030c0c681ad065e12ac6fb8e411a9a38f46c8823d0475030e02e86e9009a0104045800307ea0f9c02e86e9009a4b3c1ac801500ca030c17b80ed065d01c6029802d0dd20144027800307ce182c1f7860307ea32c49b8828104fa069c0d48203060e073c034832106460be400183f507ce0d5c30583ef196203043de807115e62aec5658a8315aa2aac2098435065206d439483dc80e3000c1fa83e706ae1f040fc8b3d168e2c8c07d83970e1252ec7004069a2e62b7c0fc8b4e80a700b437480510006037414280dd00e203d40278051005a182c1f793710f821ef4a2a806900a6084400181e3034e039c6768d871baa00c434d92a9119e209c11087ad02c1039e0f1874301cd069e01d904481cf000c71d8d9f1c061a6c95488cf104e42a49048d071ab600ec0ef40dd84ba01440738071009e00b402987ad0706037400181a71bee364471e8e411a9a0cdc43941a78316000c95488cf119a209c90b822d195632dc9048ca281cf013c028800307ce0fd412e80e70f5a0d62073c07101ce013c028802d01ea01c40d387ad00a6062c00186150c16180c308822f1b12363495181b9195508be117831d04160bc47ac8cb685e3062c1a281b919ad08be565822f1bee38246fa422f8342330c7048cbc834f0fbc1fa804b0b2e4c5c33980e723d6005408691c30f460e2a073c60b07de069c9b8407181ea013c028802d00a61ba400183e70c160fbc30187bd07ea1844038825d00ba039c3d6866906b21fac3d1844d05e2012c1178597034e4c5c243838b0ce6144c8e181cf0e590bc600182f1095e37dc6c88d4d03424caa178c003195632dc6518101833a4caa03fc0030c2a182c30186111b1a129c951407180fe03d40278051005a014c37487c10f7a0bc433485d902020134a2a92290d6201c2178c3e700a20fbc22d804f0f7a1faa03fc05100fe00b207ac04f00a200b402986150c1603d41788d0486fb189493c422f8b2e47ac2f5810d0b8d03d6027805101ea0df40278051005a014c117437d87ce0fbc3de8f5a81eb) (ReplayFast.packedGroup 6 0x1c540d281e905be40fc05f853b0042044c2b480f722510b7e20b8419082a008408986890d061ce433d871501ee44f410086d883d346e40d2c103082e106422b83210cf61a2438a800f003a02d4341868d05be1a4c7c580df1e95040e34486830cf61a1c2a783210bca07a48c9873900520c8c38a8103132626e4a50898e820718543058603001e456c8fe81a525023f6430681031a050696108800f002e083c00e8e490ad602d42df94350a923a2c26284c305020eb40d245e58d1219ec2f280a506461c522f2c1bd0d22153e19081d30d0e1a24341867b0d1a0b7c2a780c903ea1cd42f287e71a7207a22f2c6890d061ce406481e703da17948c981bb0db234c22f2c0291a661ca42f2894c8e6b0324346867b0d12074c34182df19c207a48c9873914e21ca4699454f8a9e07d44f6454f8e6a1a2434187e70e72079c4ae81bb2326182c30a80290ade153a39ac45f03ea1f2c089468788aa10fc21e843b0d0e044c0fa85691372264c37c869186461a42343c68d0cf61a2421e868308760b7c21f873508aa0c8c38a87d71372264c343898e8faf003c00e87d7137e1c247c580df08ba02e47a547d781923e347c587290e12276a3e5c3bd00411f0e20e81370b7e4f523e0c213041e107c16840d7848a035a3dfc283007e09f2309cf6123aa4c3a1fdc61323f906a60d483fa891319cc244479b8e1a531a3cbc489262e143c28387938b1218623c5c00d0012061a117c3ab045d07ae20a81ea86a712c41a94785872e49b22cec30d0b39113e006844e88e710e423943418c9249c219bc7e3066d08fe1f3823e8553000c6c3428b88120d0211bc2a9051508361068236831702b40c5477fa886481a1e9c3d329491dbe18695328a472014a11422f888208ba17bc41d05ed0afe15f85228e570bbca1b46ad882238722cec41125dd03be1d580ee8a3b0f0c86e43bf877e4cb20a0c21502810c0e21f87e506050386189872b060e1a5c356851d01c225740fc81e7124e466c4c940e18d2e038228ec59d0a391ab61838697082e147418386970b3b506c2e3451d8d4a278a0f4c213042a1ef421f83fc81c30b54108800f0426083c0f4859d082e1ab446280290592495425184ef0a3a151c108820f0ede239c6c180e11b5d1dbe6c880e11c211cae18380eb0e551cd63448683087e4972399ca350e630f04010472b806a271a392c6db0dfb15a4223844b0df91c76392820928111c6e38d8ccc8b3b10ec18f859c8e3708040fa89528dfb28ec4f186f98c82149a37ac31b0626278a367c44d040a1aa44a68927294e24fa306c6cf0c191bae2c4885c8dcf278c3948a3a8dc7191429346e1941610b44f146db8db6268410489b28db707d40f98a348db3257439489888daf1f8c51d45a18f1e1682367c09f28511a960ff805e8b730d7c3d9835686d31794250405f80be081448a405f8bce08244c1403581d619ec0078017041e1b3c0c683cb180638dc3788279006a0ce48ca931700be4ca41ae405f8422083c3d5879b20c240d484290b1211a0da43528039251500d607586cf0796300c34f85b9006a1eac02f45b98f42017e1048112806b03ac34f86cf079609e471b8211006a068c1c683710412286201ac0eb0d3e1b3c1e58c0304f238dc01a87eb0b4216e436b839500bd1b5e1048a028b731a2433d8715041e42047d1902720fa0d242dc403581d609e40c681a900691b3e36783c10cf11b3e075869f040a1b3a368c3292a0d1b3e10489468b43084410a84452a490d9e0de836685c3054c2d442db85c20b6c82c439d85121ca41b743918f5232ea1b3c7bd0896464a02fc9c50d1219ec10787150e12429c818834520f900d68428211041e3fbc83090351f56017c1b38343006a481440590b10f3642ba13cc31b0632271a075c215041e03ac1ef85a1077a0d64816827886e31b3c1b883911fcd0dc61b8839d20a51b3e841839d1fd91b0631092028d173da47bc83711ea11686360868b01d610ec21c843f087a265c4dc899d0c82264c4dc898f0d121a0c33d87150e72168439487091cd91b060fa868b804203ac21d8439087e10f44ea8a71136628644f68a03036e19242d0c329081a0a9a075c3c701d60f9c22d42798772300a081c7090e0e273a07bc2010d1503ae1e3845b083203ac23189590fd208044ea40eb8e1202dc8c98419001e007405a8415004203aca1586d701ee0f1c60140f7841e40c413c907d08c61eac853834512c2080450140eb816e464c20a84190042003c00e80b50d1219ec38a80eb020603dc7a08f1f0a76084407b8f2904260bf47a382d913da08044ae459d8426085420b8f7b1e6e0ff222ec63108b900862f3869f0bb21674010892b127e1dac31283c71c6e0c1c1908323124e248414487091ba61684a46459d801e005c2f1808a8043003c2f380170bc6022c2f385d9001e00840a685d10b3a1ee43d386c10d9b3e4401181970d8b067474c459d8d3e0f1c2ce46c18422005c0108215030652540c346af9202241441f87fb29a20f54229469f8bce1a7c04946a9944a081449c469f801e005c3db85e30f6a022c2ce40938d3e192c31985d10376179c00780210d1a1764335814d121214648a183e7083e024c30c469f8bce1a5634d869512611a6e10281f912d11a560ff89148b8f171c34a89a08d2f1a2433d9145083e1c4c7bd469583fe)) (q (ReplayFast.packedGroup 6 0x4fa21eec60b07ba179c49943dd8c160f740fc896a8d2711b4235864510c50f761d0846708da1a7c1ee88a10cda1326312858487bb17443058a310d2628f4322846d08d20f742d489a302a6056432784c88d271a7c1d0860b08ce11b434989a325d640fc2d089c90c4a10442c2889911fe460234fc6330742182c08c81231c3227d2349c3a10ba2182c1f88a308743182c34985d907411a5e0ab84c28c2b117452f459b88da11a430a43a18bce25042e885e3148a166c53383a112f218b43f391f7036a298419b8a1502b2130c32389ab1b664d840f5868108ba3d7429d878b13fa052c243811f0c210e862cd84190bb2299c1fa87e7087e0e8234ac6610c664b340dd87bd23ee14b42c5459b8c161a4c34a859b046217644bc459b8d2e1a5434d87e908da11a434f89ab12aa373c20c8dad13324de448e899f02b210c42cd88530b511a7e2f3869e8d4b18cc8db469f83da17644a046978ba21a5a34dc5d10c8a19244be8231135d1a5e2ec8a608d2b179c34a81b50ba2176453089410c8a07944d5936102a618b426146958c161a4e2ec8a2c8993132450646918c8a130a346c62309fa006600c85848d13119c23580a10c5613f2343c46708da11ac31487072639130e236846909851a0e63586188d0340fc2a38e6e8c17182c2f3820503e62472305c5e709e6182c102893a8c17179c09e860a8cf7112c07041d18a16444c0e8460d8ab6183211ec41f0fbe029c8a180ad047919e6233846d17421dac91746158692449a306c46708d201f425c460b83fe081448b45e5890e121400490508b8f0eac9d845bf88ce11b4235862309f600642c145af825605aa2d0c633083e1f7c2a7c255228513ce203862908ce11ac2b08707274a3882261c349114216a224ad3b90e1a24044488502891b228433685848917355448b447f8c9e18cc335445183f2253a1f8c647036e11b423584f307e10fe623684690f0616ba1f8c8a107b90fbe383850287bb11b423481570b510bb620a9242843b090c1da8441043a0bb41824387865a0eaca4b805325fd0da615c80b886cf0cb41d3813f275200821a4c46b08da2022197c56d20850be65d481f518b50bde32781e323f90bce20192d485bf196427386390186051c1f783e723fa00448a141478376051c30c42c39cbe1114a59801e856f107c0e742a591b623748a8915523e909ee8dc810e84f3192c2b6848a84eb0d249228220801f003c2284255801e0e1a127c00f065d090600783dc847b003c23f423b801e0fc2046c00f0119039e00780e6827b003c09e4231801e0fe2008c00f002108be0078254845b003c17c4165801e059210ac00f05ed084e00782a4841f003c13a420b801e09020f4c00f0929078e007823c82d7003c0b541df801e08ea0dcc00f0461069e007822e834b003c116418b801e082a0b7c00f03c5040600781de81f7003c0dc40ef801e069a075c00f03150386007816e81a7003c08040c3801e03ea03fc00f01a501c600780ee80bf003c0614053801e01fa028c00f00e101360078052806b003c0284025801e0132010c00f004900762fe91fc802f1e3472f400f801e00d40f4400f83d2083c010805f0d2e03ac4e391b913c60a2420880e100be1a2433d800f0426005c00e82150f7a112c2d0824f034a282c4f9871506521c241318ddf2445085607591b913c60a240708a3b0c82085438486fc842b196451d89e322b603043738211886a458a070c0eb01c20a7413c402183d2084402f80210e624fb433c421181d628d401ac05f0d2e00d2107c1e9041e03ac94a420f83d203ac02f86970f86008436d40eb80be1a5c07541e98d4a07a41e386a503d2017c075841708c6116c21e87e90e3507a602f8211041e25a434d94090b8e104c4988a350c9e085413e827b00420adc3d5941b0dea07a215bd03719820d7210ad4090e65069634086e082c70a24a38402d805a1314014410382c6114a07bc62127122e82049c85d0c31017e0d2809301ee1a2433d810303fe017c20f91450e261f0404d82b7091a085215bc7eb06ce1b6a10ac1ff00be0b7c1b380211b9e4fb435487070d9d040e0d2809301ee1a2433d810313c6085420f91450e2628943e087070c52026c9bd8a3b06ce1f8c36d421581ee040c4f181a501261c742e3869512d2104c10a82b712d218b4512870701424dec36b42b78d06005c2b687190ba60da210ac1bd060e1a2434182150e3e1ce4179837b0f7a0d9c51282b705863282081c0f7020603dc8dc86db091b46e416fd29527da1a7a0d2c0f7060e069438e86a512d2104c2e391b903d30b7c38f81e885bf02fc37381e986f6117451241a581ee024c344867b0426083c0dd841f228a1c4c16881a5022608240898a250e0e39e43929192834b026c33d86890e2606ec0d280211b9e4fb40f487070d5107a673c9193252a111c1b386ce834b28943838a250cf6003c0108dcf1456123488084790bc62882049c0f7064a06940f482df0986271c384867b0d121c5473c8093001e084c00b801d0f86093c22392948987130c38480930f86081449044c38cf61a2438a8e7903e60814049800f0426005c00e87c3049e111c48d42df81ee0b7c19241e981ee0c940f482dfa3721b6a0f4c1a5001e005c00e802107821eb417841a581ee0c94081d1b90b8d03de344867b0206115c20a8419082e) (q (ReplayFast.packedGroup 6 0x17841d583d107b626ac86f820907ae28b21edc3ab07a24c5486f8209074227d44cc83d7887a03821e8c1f507570b8498a8a050742178453141db888e01fc0ed43a18c4a19e20fbc1df25d5036e17083a11292245c31082e1129218fc2d1846d08d2036c3bd883d03ee253c235846d114220240db891d0896196c1ed83d107ae22a442a91550c2a510c1d5894107e218321d5c7c70ec6054c3bd8679125a1e3c49788050f160ddc1c982f083ef0b844a480db0ef6166a06dc2e11292036c0fb859b129d07de170894908d211b406d883d114218fc233846b101206dc71f8e270aee247206dc0db129e07dc49785fb02a60eaa2fdc2e1129218fc23684690c2a16a40af85fa83ef036c4a782e112920eac313891d03ee24cc20c95168c4f054c975894e8c2b11b423588a1101206dc2fdd2eb12390eae17089490c7e11b423485a90fea22ec1c5c5690cbd036e170894908ce11b42348783125e17ec4a08679125a10741d580db02a60c74450866d0b0a160c08c87632761036e19682e112920e2c06d8443126607dc48e45fb8bf6183649982e1041225222fdc2e112921cbc496840d0c7e11b423584390bf624740db843710c21a4c4888903116e1f4c3e4873d0cbd17ee20c800e8b3718fc2368469107a166c3fa83d727d10f761ee91d88537197c14d84fc8aef130434043a1840e0e821eec57701850e861d082e1130a0f7453145ad809a23aa2bfc7eb02250f7617083dd091b07b44da44518c52296a1eec65905c20f741f8c419087a039a1d0c2e108da11a41f884510c8a16b44c289b50742189430a8a5b0afe17f42468205146e10f48fe81530b52130c45285fb1112183452546158c7215fe17086250c8a15fc2d1846708da11a42468205146e4b3408c8585112a1a4c2fd85ea8743114430a85a30afe189c322846708da18941d0462785c2119c2348e0d197213342f5461588a21894322848d88ce11b42348195033612342d445ad88a215fc2d182e108ce11a42d686271c1a17ac26686151971189e2bf85a305c217ac22885ad08d217ec30ac61d08ce11b423481950336123418e45fb8982136465f45bf80d6414491345ad8c3a1914233846d07431a4c26188950741150621e801d2599118630e846708da4e1408c85851002197a228c45108c112e61038a7288c30b841038112870307ac1c0445185c2081c53987e505c20f761028a368743063c2c242e187ba17442fd82e108a20e84536897d07ea10fc2a043a188a20b842fd846107ba0e8425c898b0c664bcc966809b023218542d3c46708da11ac34644b98bf60f741fa843f097215063d492dc89730f7423083f50ef611442fd83a10bc6119c236846908d625bc312845d12ea1c1c27d85bf1116223c3b5889f110e22644b185ad097216149f08191122d114622885d107ba0b8453683a10c4e17ec230846708da11ac22e8a550e0e13ec447854111322804093858488a30b8422886470b4e1a1c3448157129d1a261ee82e108a2169c323868702be287c21c81530742189c0da85fb075e3b041f0869f07151a1e1d08627036a130a2d3c6470742189c0da83dd0d3e0fd2228c3a10c4e0b842fd846107ba119c236846908d6169c22889bb07ea1dec22e89a70e0e13ec2df888b0ed6227c4cc85ad27c2056448e445185c217ec23083dd074210f4343845108ba4f7c52f8a0901421a249ac82e68d0f0f746d983a108d24d840a9864f0c4e178c233846d23ee0fd4340877b0b5a228433685850a7617ec23083a10afe178c23384690cd6439431881c522263cfa2d3c3a105c217ec23083dd0afe178c23384690b4e36cc3438a1f23ee1a0422e853b142646dc8728707014220bc8898f408d0f0b841ee937d28ee11422d3c2e107ba26ec4cf864d29d10b861ee83a108ce11b434b864505c206d43138693112a169c348859b0b0a160c0a987830232049c3b19361133e0fcc4cc45a78bc6074c08782e10d2e19141d08627036a07943498895110a070c23083dd08ce11b423484b90d22166c2c2807b02a6057c3bd81190d520f240d942e18bf6117434d86970c8a17ec1ee83a105c225d431982310b4e269c1f8893a85c31a6c34b864507ba0e84233846d0d0e06dc367888b111e227c44c82e10c664b3408c858485c30f74236846912aa0b849b046cf88c2119c23593968d0f1a5c32284610d0d1a6e2fd83dd0742188c22e89750462269c0f685e712751a5e2fd83dd0742174434b897d0d361b5c31186ce8daf17441ee8231135e06dc979809b0bf61184233846d08d622ac44884fd0d9f117452a46978d2e06d42fd84610ba211743438a548d2f174420983a10c4e17ec23083dd0c9226bc0f5845d14022954050812726ba1a222fdc7e907b911861ee87e90bf6186c23045fb87ba1fa42aa85d10bc6159c52386cf149e1a5c2e885e3148e1914319896f0bce17ea367c5e30ace15541ee932f0c62158452045a787ba0e84233846d08d24b3420c81191d82169a34bc66b0c9e18f41ee83a108ce11b423485e70bf61a5c966841902324de42d3c585112a227c34985a7036e1e0c4cf469792aa245c0db86968bf70f741d081b50bf6166c261843907624de43bd8153249117ee233846d08d606d42fd859b11321e0c2c28121125d1aa61ee83a1122e24bc09380db12591a7e3bd859a8c1710c43c185a70fea) (ReplayFast.packedGroup 6 0x189e39483cc8c2b36cc06091f70fce1c7c1e6818916690f363838561062647e43a883cf079a457a2d3c30b05121ab22bbc50303f22d52281c5030aee0a8423385a68c1b104472c460b97ae2e5c5c284110e124ef434e883f0bda4fba2d3c2a10b4e10643f493be8bf70c8c23645a789024bcc04d81ed17ae2f2c5cb862929f115de28185768b37444c285904a8aef07b45dd4503a3720a841188c270462140c5fe8849027a31e2281c2310c66107c8a282b7228631e404d80a7015a18a4383823b26f6112c64142a18a062c04150820519010a2e8aa95430516487a2a0c41f001d0a2e2f8828a8a070a84103820915c913f603f94c289f713b4a2744f38f32397a261d1b9158112568dc8b348543130c15084c3193213cc2618495087a30d421a84fb08321ca4189829b181a451478b8c928537212414d8c9289f72c040fc8b708987130c279d1b90929130e24a84f309850bd61dc82f489e70e0410382011511132610b86ba8987081c5608b03086a19042b487290626149c100848b0e122a2457b84b9a28a2aba24cd4450201125624a8bd503da2c0224ac1f5040e2a7a246c43f0fca4dda245c64127a50e063f2838089034dac31981bb0f7a19348fb83f5265e14b434a93cb0c310bde3198fe52286010c047c44305ee023c8b64471877a181200ed44122ee4f5409b85ff014e077c00e83e9022e05aa236c439075a181207dc65701f511ae006851881f71f743c380fa88d30f0c97344678fd21172230c0a903bd11463f1818887f30c7c99f43db8fd24de21e8c407062247e21a4ce5f0a8e23d2170c6b50909036e06d820105c20f6c06d862d05c2036c0da846106922284228894908ce29a40f389b505c20f44539843d0cb247f48b5815307f2286a233c2e101b611444a48d5503ce26d2230c2e107a229cc32489b50c8a29a46aa894908a307e406d43f389ce39321e8c2e107a20f6e51b81ff01b50f4617082a087571264273856b28650e8621e865507b61ae216fc56b09010ace05480af00410a6e45986590272456a0f8c289042104e606782de81b7036c09c81f108a20f44103829b056607d448e42b38536190432a8209126610f435c83f1288647f44a08179074224b4080893b0abe47fc1d5429b8c8207d41f98d5505660f7c0e682090c42119c2358a2d074227d49ea93150136118414d8a2688c3157c51343f38c42119c2358209134636b44d583a113324c549ea89a70136169a1e8c46914aa0fcc50083a114c211b431091bf07a24fe21f9c64108d229546e78a610c42119c23584710abe197c45c888d0cda13f41f9846088e3082451843d181360f444e9446988d211b6103894488d34c5450083a10bc22982228c2e10272036c53482e108a2175c4a4445185c2119c2358205146e106422889d703da26d432a86b9087a0fc48fe8a630c4a11a48a193850c72026c24a8a5a88d31894170846708d6046412a84612362226c52d88910e1a028c281445185c2081451b848d05c2195435c843d07e247f45318179228a11441708679057a2812230c46708da13221f9c09b17210f6e12a91fc8757248c15ed4410185025e04b85ac83e304e406d82e1057a0eac0f88a69060628da0f8c3db14620cd43f2894503e20e044d743db86061884236846b07b6268c0db864310c622dc47c865f04c615744e49145144d0f6e1818207118e24ca1d5c2e1041207cc1028a69136a231c4a442bd82720eac52f82e114e6157c310846708da11ac1f9809b09fa223c44888991202082451e841907b6299c2c2858302321d8c3b58a09077a0d741ad83e908b60af49dc89dc87e70b84539846102324e141f9446185c229cc2af862108ce11b4235870709f6223c44888991202161453383db2a8628f21d5c13907560b8453983db07e7082451e43db9b5a253c17084b8875718e41708a730c42119c2368a6707b61dac50483ab11fe226423843ef8af605e40978f6287b7299c1708a730c42119c2368583113223fc1d5c2e114e6098c8a289dc82730f6c4b580db12fa0b844c281f5040e122c4aa40db88d204e41f9896b08c2255406d898b25d640fc0a983ab0fca390c2a380be81b704e4230895501b60fbca34896488c304e417081f513090eae09c83ab05c2261431f84c287e704e41edc2e1041226121d5c13905c218844c2413981b60eac09c83db07e618fc228846708d60824513855f0cbe47fc45c89c9111a107c64484fc87e70f6c1708a5b09e628da1f7c64508da11a430543db82721144170846708d64e1404d83db14b60fbc1708dad14c6119c236888b111e454444c85830ec61dac19a8a0514e60fcc6788a1a87b704e422883db0ad218fc23081f5134d118696685fd270a119c2348541087a456ca21815302ce023c2618021008e384c29a8e0c87b718fc9c2809b08ce11ac2d3413988a2119c2358119027204dc1ed8461013615dc31f859b14a6169e2af829a8b3715dc31f845108ce11b42c2866d117219e432f855f13f515de1708a6314b615842d343db826e04e417083db027204dc2bb811908a2166c1048a2c8b3718fc233846d0b0a19b445c855f0cbd118609b813908c215de52983a113f5118609b813905c211841edc3db14c5118609c855f0aee07d431f8461135515de09a83d688a30b84310845087b70e8450243d188ce11ac24a43ab81b6)))) (q (q (ReplayFast.packedGroup 6 0x3872280c6290a0116be09a85ae87070c6c1c1424fa5c2093a2dfc74b0d9d153620f86da869316f41a44163861a058a176c43905d9131626285be891b1054246408d88820232163c4030d5d03ae16380ea85b7109c2128c1a85af03042a681ab05b60b5a37cd3b917dd0b5e7c1909b0a9a0b5c0d5906a8deb048462246f384121bca24ac49523f511d620184748de7081c15e87da87070c4c18c8bdc8133456c1f5809907051b2661586bf9802212463e424fa51e093a02ac4b500a90fde05b86c907ed0b6684e912b20223d14890906d000a42a435f82d926211b9e21e86508dc30d149a846c98e061b2236dc13104311b6611294268ca319448fe8179018501be037806505051b5e33991b48da349ec36791190e86448a367c73f0e92446a359c67100160532350c2cf0d660b2215ac003082e0ad489f45bb8ad21be21a4c5bb06911a6e02091848d2f030c0274693837e4d32055c4e70a923364120404f809e02ac01046878e0e550a2c0c41f228509d688f911d1f9643bc2c086a10eae09d22bbc70706261d4227dc219056d013e027802086bf0d7c3cf835689d31e643d2835a86a34e641a9835121c90146053805087370e6c56e839515a105f60be817909f50e6e1cc839b1881013e02784e880a302b402840998c02026210cc0a70431140e035950c87fb022c823806503b90af632e82bd07fa175c93443fd857a175c1fe803310890ff60fa820707fa0af42eb8a91040e07d48a28a9b06061a5455144c397a61a545ca43fd857a175c42242d1976e1a545c742bd837a19540bf84c3083e451415e84470522456c8fe80cd00a202b4a2081c9056e012430182d107fa4d3c78742bd840e130c28186210aee0af21a5c56901ed0af632a843d23fa05e435c83f11aaa05fc1818add15fe0af40618ad1015a0ca43b5938502320d2c1c9869a8aef081c28184c30d720af46aa91450aee2b3434a8ab48aef190432a83f11aaa45142bb8abf157a18262af80f68aef19541f88d55228a1a4c34a8af48ab70e5c36845038bae081c1048ab90986451457085030d2a2ba21f7c3ef288206e4061817d09f7014402784fa8a0740fc3c680c11cbe1c7c1e642bd87de0af2261d4a30bae496a24ad1f306790e9e00a800902990c160728ecc843700542504219815a0082003c2190436001a149c72b060904be3ad81150a3100ae1d38223065a38cc01593a90de60a4c0978020853715dc24a829b09860c6460644958a06125414d84c30c121a1c183843b078a18142ad46878536130c8dc860986260c645f044c38a060a6c24a84c30626052461a44c38986140c14d84950c12156e100855a8c13105c183919a8987125428184c307ae18245ea8149186a03243434609892a140c26183d703ea052434b407f888e0a4420f849707f6076c03f81df0c12456a1fdc16702560fea279c24109e51aee33b88ec86df1ca4144836f11f1182e152875085370a6c2bbc5e709290a6e281844d0536182c2bb8b7103ce46e45ea460b8a06113414d81f5040215dc8dc8b168aef140c226829b10961252281c3870aee140c305457784120e1a281d1b90a050e1e1c385038aee1aec281860b83e62f52281c6bb0aee125461a857f089607fc5b88503181a212430546bb841215da35ac44b0a07038424bc41f10b10e1e64081f5070d0a6e2bb8497186a0a6c5b881e717aa140c6068289013e1ab68c1869fa55a236214dcc35092a0a6c5ea869f181a0a24064833519321924354c72904211a7e61a829b17aa032424a8687a28a324c19a862719310a6e61a868705363032305c29519250a6e21e84190535125e24a81f50402182c24b8b29040207d458b8b350ad21c2437c837516e5125e24a8417092e2c5a305c1f50d3e182a346c2b32361182e24a83350d521a348d8809b0c151aa624a8295092a0d3e1a784190792515c21e94690cb203848ad8135010a3f649c28601008a1ed49ba82808d3f125434386978d2e2e5a34dc3230c091a5e8a28bcb066a2f5c34ac55f0e0e1be2349c33d0bff467c5d04577990208045aa81f5177612542bb8c2682d7029c2ff816b03be045a2bbc57717fa212414a8c788aef15a48a2841f18f21c1c37c8c830896216407044618f7a139c248865727921862003c0070aed0e1e8dc8bba852b196486f86390272499c230838282db106c0de832d02da110ca078295041e0e1a1bac3c9087a48c43f28f4f01f60dd407042bb856a0aec1fe46918bfa3f62343c43d0d0e1252346cb97179621245c24689887a1a1e26180e08ab707d458b450389f21252261c135015a4e1205ac0b50c2912561508503092a130c57b81ff03e62a2409e8a9e8987130c0f98a9e8987101c0ff8a890c66130c55787df083e083405380ad22862b0411d830f08962c0c2f18aef0ab62f02261c8490985140e1028494847b1db44728502841b18cc11e40db81b608322bbc0db115d140e06d88ac8973036c461400781b6001a24ac49509722b940198a8903ce46e454f44b9892a0a84572846715822bdc25c8a8903ce2a7c6d980c1079a189c38f91f7160512e61188a9f09020324581864906261ca41e6821115ee0a2425c44958a0612542bb4681a566060a33cc58923b1185665093ad239514063838500892b07e4150849508ce0a8224acb67092a07b458b44959b66030430a8b73092a) (q (ReplayFast.packedGroup 6 0x6457a8afb23ee19342408a8503ce2a6c6d9936129d212343c58acd0296049c29d85470bc639cc57584870c2100662ec8018814f14ec99740198fd20a6c0568645003208c421e81eb0c521c1c05381d10a86105c9b78a7b26f2117c0be8ab5156e0e4c093938080330a6c05686450fd2006438381d126de15843ee852703ce29ea00cc0ad0e0e18a43f4841926f206149b5811925e6026c14d86450bc61584087852700322a7455f8ad926de057c33a9018803315cc23c8018815b1fa4098823103d618a438380ad15fe2a341088ad0815b193c9b094e90f160fd48fb87e903d636cc21e823101f6151c29d86ef0bc61ea42b08e73090e117c1a88417015904c63f4829b03aa04c432694e9091a1c1c0a786230312087453b8a7b14fa0834323843301921dac9d79538843b188c0f38a93042302843b59539120e0b9a106ca7702be29fa0ead2f326d6120404d811915fe18a438385730bc6043c36d801980324c2a0e8c675017616cc7a5417d90122afa0a7ca9d03ce2a1a098ca8d03ce2a8a06ac0c90fa902b65558a8315da4d8c56540a7881a104c53e407185e20754038813115c207fc5428ae1063618cc3ef820d157a107c17b8ad7014e035405640a7814e153410a814f15e902b6570841f05ee2b5c18d820d05b62af431991430fbe029c056823b08962bec2f18aeb0ace101c39492b902fa45c40a987ed053601cc36a8783121a243c48988510fee1fec438875308a62b343748393254d053e8bd8acc82630bc40ea80710262053c57491b910122ae20a7c561207e4bac2d092eb029e0cdc3c587e30bb202fc225903f01f614ec2a386ef0bc601a4739848706a104c617881d500e246e43e981d1042204c4215856103fe29ec3ef841f0bc6026c17b8abb080e18a434382c70bbe23e42fa847922a21f4455f85cd0fcd084603891b90fa6109c108821d0e5215841e8421d83a213d42b087df080e18a434385e3013624142ef87fb0db6114c6e7839a84230744327844302fe45b48fe829b0182168427a87290c8a08441e7854283a31f8c05f871f0bed04c627a820d158901c610e8ae103a22a5c5749259083e1f7c056809b0c96178c08786290e0e202455c807115c6373c098854d1592034c2069501053e23e4480871f22a2224468a85010ef613942e68553053635c403a8cf1232e2b4a038c7df0136158438381bb08f24c2c2ef888b081a45445648d1500e22b4c3c185d10535074610e8a9715c2496420f87df0fc60cdc2f185d9031217445698185021e2b8c0e887d30536057c23c87071fd20b147fe421d854a0872163c4070a024d4c71042a583e6158492c85e3021e1f7c04d85d9080e177c23c8a9c83ab0bc40ea82a515c20b1c8dc8ab8858f212455442a5880e0c6c1638aad0e1215bc57d842b23722af439482a50bc61d442b38aea8adf2ab4384831b0ade46e455e456f8cea0b542fc42c78f9e0b1c559880923722a92163d1b9080e3884480883f0e0e0c6c33a83250ac2028c717948521320b1c79786e9042e15bc1c994cb285e0a123e7c6750f9d1f6e3f180be8f9f46e4383831b0bf30c9440845a98ac21f6a27ac1ff1519114627a93bc83ab0bc40ea8ae1043b07cc54d41d58e0e08745548319014615842088a9727721f3c717879b11f2240422885e3113e201c4488ae9021e1404324930b096a129c2fc8ae3020a17340ea85a905350876383862924b2101c18d868711f224048a88807112207cc547856101462124717837b0a020b1c27f88010e3e178c2fa8451021e2a8c98584b5178a2a74082877b1b9e030410e929290231f8c855480b8e520a7a400c1f3152113d627a847485e32be417888010226202c561880d8f6e215a405c8090fca2c12404c6290e0e189c06f937a90030bc440091b9006649a2178c80310122be45618151083e498c2bf811315ce0c4432d844b25d640fc073944301822bf41e6871f2896005c72f87990f1e033c56d878b22f60bc456748099002200e8dc926290032b0c558884915f11f9e55b87831581014e2208243076a014ca8747dd94ee51ec54847db8a4e17b49bd47d795022b8c0938ac88fa70c4c18d8ab88b67028c0508a7889030fd432691f70f7a06ec3198481265e14b42d947cba3721f3a3e1c65b0f83112c975944327651e960ac815717591e7e3cf8b3f02462d923cfc11f024231323c3c4192a591db620a93788eb705640ab8ba88b0f1dac2c3402b8f7a00aa3abc3a523dd1d2e78e8333029915062218540856b05043b182b506b11cce21e83230e651cd639a86b7040e082457046b78d6e081c39a820115091ade01986b68e73082455447358d6e46e4422830303ea081c55181f5040e0af4547855f0c8247fa399c3c70c091cc612182808e5f1104921472b82324ec2379c55d23fd1ade37983030d6e1cbc395820715791cbe35b820715f51cae35b86f30c820af438d86b90182081c556872585120c2c354471b83ea081c54d46b78d6e1c6c1038ac48e371adc32082bd0aba081c8ff8aa48dfb07d41038a908d6f1bcc10386b70d72030431382bd0df91ade10387150c82081c15e86b70e35187e30f889310ce2f0a35bc55d0d6d122e394830d09151c761008a7c8e3707d45474719840229e238ac1f515451bf64248ab28db72bcc23c8afe8d9f02840518b1c8057107c01546af8632) (ReplayFast.packedGroup 6 0x4f5404d81371b9e10741e182b50a4247bc2f48763042e043c2b2865f1172229c336953f058d114e1048bb6858f2e0c1638bb8856b0fd432082b488a311040d381f506b60fd432093150bae0a6c15ac5e9021e159432f8209056911061ad83390736502a215c2091a110fd61048bbe86d308041048b5886b70ce41ad846f07150d6e19c839b03ea0ce41b48137262a4e1404d848d07ea04241ad833b17010fd6019836887a3104494b436983ea12341d083ab0672098c47c915108de04246ff83688757080458343a18c820da21cdd1b900550e4640e88410b9e217a02cc25300b1069e09b841d03760cb422081a70a4102fe3b880be85bf18fc14d42c189ce0b7a10ac63905820852133c7b7072102fe3ba8267031602fa0d3d2f7034d0d763d8835c84cf1dd43b887990735091613394b08107404486981931fa101e6122808300f10e6e0c58e5e87170c24115802b108a07d4246820715460de631083678c7e15a43f886d4869b1ef432b855086130a6c184822b00560d340fa836686d3080458d4367857a0c0c1adc8490d2a2e221a6c1f5061208ac015834d057a0c0c1ad8b8106222f3a1adc303262a17841b3810f04020d6a1b3c2bd0a960eac060871f04022c6c583864106bf0c2c0f8435b8ac62c6c58a864109290d36184822b00561cd432e82bd24d20d348d8809b06750d361038a8e86770a24186869f04c50c2614d8209045600ac0fa830886671c24208880a86130af45be884528164c5446f42bb8e5207c2115c109005607d45c54109821200ac0fa82bb091a2e6c32081ab262a04dc9c28b930136157c19982bd04562e5c5c68707061233c2199d3151726157c8ff8b768613187c48842bb83ea08245c7424b8c42098c2b19388845745dc301813703760eec20a8439065a03cc15d91ee835707d41008b0881235354048836882131bf4015c1ab00560824115824b005608240d5822b18221a24104802b035608ac084824b84022cb2084c02b041206ac1158109182108ae184824b003a08aa125cbdd066630ac320824b0de6308a199c22b0277007409d424b8612092a15cc23907ad092e98a822b84022cba0d5c02b0356081c55a41ab835600ac1de824b0e6a081c100822b14f5092e10382a10427080453d41ab805608240b6c207157100ae0d5816d0056082410986b50496105c3f2939e842705b40d5820900560af427c8c4b188e50441259145237e3d9c8a28c430abe197ca3488b7287a30e20d5c1ab02da0824015821306ea092e1008b3a842706ac0b6802b04120cd45f28849052a310a0d5c16d042600ac0848201163e0c445a14109852a19d41258659087a4f8c1e4865d22d60f5c09a8085270a17a402280470ae215a43da87ad0f460a0487890cd1f9a4464892825103560d4c084426f8142027c5f4421382da00ac1048c4b17ca10d4245820118860a5459d416d84de00ac1048213070205b2137c02b041205b413782130543196420c88b3027251ba137c207159a1a545684241887a1812109c2070e3905b61038ac88057084c0b680fb0055084e0b6802b26d200ac0b6832519a23d3c225814186ca038205ec569017904ee1e1844b207e04ec47d877504820e8a015c16d091a05b432d844b0f7a06f492d903f25d6510c20e952b019e1cd410581c9054200aca20814104de0ae43e1821306be1ebc65d42a18a46408c1b3416d85420824100816d061310f49ef83d70f5a08e2152c43d27be0eec8bb801d0bfa0a94a3741b985120c2c6e981af8ec604ea0b6c30916b206bc15e816d16aa2d146788911112618845ac8641071506be32083c316423cd414481af168a175c5aa8cf10f06242c48691550fea1b043b181b9047203820dcc5d716aa0f0c1f483df0a3a2d4c68f8153299a0d6c09681b8835f10d4196940f035e32d4060877b046a1f448b082e286134c5400e86bf026e38642fe916b0bae504420e81cd262a3d9c14d801d07160ad645b88b922a2455467886f918b10a8610482010542081c5408ae90d2a0c44570914515510a8620a83bd040e0a8415a82f1061208ae21e8605082a1964a3791fd2886033c1059385045647bc9d943118e1216ea15ac43d0b761c24a0f8a7885430ef420a865d151a18842b482b5054218fc32f42b5a3c210f43028415037a22e48aa826315664514a208afb0e0e0ad490e4309887a1262150c2a105e31adc172c639259a0e840e742db8fe6172c01442c788060c24a3c420f8f0633c44518d1e81f740fc22583c301f6038410792b708d21dc4279413b9bf2524c0a040fb889603ec234813b0cf50ab6138835c854b1eb498a8f3b27a90a7e056871f25490a3e56d8b050f062c02145cfa706860d1c81893fd214d08de324815f0f060de210ecba10ed6049c1a64211881a54d2106c8f91086217c32b92a506521c7c0568c5a82d305a419941d585121c240ea833b046e053a0ead3c5067e52d415641d1851621aa08bc3e1022d062676d819b1f6905f618882e4829f0c349e640258dda009208dc40308a1036e215886e815b1114a8e407188260ca408d8767068e1da43f78373051e036a00cc2f100e217442ec801905362bd40568645029e2a140f38a9b0fd207ac5668ba111f2240c8a887f91bfe0b9c55e809f26de2ab20a7c6450ae610641188a9b0fd24de456b813182be1e0c2d58cf0815b))) (q (ReplayFast.packedGroup 6 0x190453d86211bfe15a43f8400f801e00cc00791b901cd003e0a38079040e05ac150816b02120a6c015840d087a106417880f702da05e40078abe82f3042414d863f087a1064007854315e905b604b800f15fd05ae103926502d6451438d8809012e1c520a3c07902da06ac073802b081a051c8a2820702f106ae04b820715d105e603c83110e71051e3208079040e2b842a18ab881cf211403cc14702f2039c03c81490356025c0fa8b1b00f20af41bc829a82f30eac0a3820f0ad207d403c9145057a0a6c310809702f22f3c1b38b9282f307d403c91bf012e130c0fa862100f20af414d863f0cbe22dc8a8809701ee0cf49ea809b117222343838178828f051c9558147012e2d6403c82bd053618841b38b2e828f01e415e829b0c7e188404b91bf03ea15a4145807f069603dc32f8147116e45448e6428b80f2451414583ab03ea0b42145c1f5040e025c57483ab177d084e2739282828f01fc148841f0376051c5cf8137075247bc001872e841f052403c4147863e03ca09ad3b70582120c014820e8213355417240e789f201e204bc097028e04d4104865d19ee042442293d501360af414d863f228a106c073862106960a2c383855d0cbe22e44468179a61614e20a3c147012f025c1cd4147812e04d410481f5173d025e04b813524b60824100814681ef18fc07b4147826a025c2b48147118e0a6c31f85e101ee2d4a0a3c097026a502a073c1cd1089025e104813501ce194c15e821300f218e4422844b25d640fca21801702f20acc95d81470aea025a0a3c079067247ac29d920a81cf04d414d86570766112c1d5903f2886033c0a380e70b5a107c16183d1815e04e2161c2070f961ce20a3c13505360ecc81f92eb0756112c32b863f03761ef41e88639228a139c1a68139028e1dfc28c93c9015e0b0c35d952687a3081c17880f715c50ece31f8135108a01e48a291bf051618241a543ab813201e21c0c11102990cee1d98169043205c454c42138e6a0af403c41359792081c09a4071885a01c209ad515026a0e0403c821300f2188438c830d0ad20f4438f87e5106505ae03c81f5151e0cec424809b23621c6a09ac7e5087e1e1c03c84648257165c2f54099826a04ac2d780990026086209ac49701c20fa420f81c902d6450a04cc659026a04ac2d780c301310e861f091d687171f5c37a8375823e048c5a94369a2aa20542098c9b038e1c0c04d92f486b715f402f434f8e0e0e549d3421d881608720bec42702f9083e32c820e81a3100406842159b9e0852178c56900310b9620c82f080a719dc02942df8c4a161a16bc41905c908ae1158c1484970b5416b40ab8cae02aa107c1bd07b9069e268879680f3178403c40bd85b615c203cc0bd034e01e40fa8b8280f307d405e81a700f2083c0848b79066a2e243208ba111f245446ff803316ed083e0d383ab017b07d4107807904960cd40d38bd308320c4405e424b841e069c0fa82011629083e2f4820f00f20cd430e81a70212043c12581f50aca1dac5d080f711fe17cc320889906fa160c08c8479259a18e45e7424b83ea2e9c320824a841f01e40d3820f0606043c12586430741083e0d3820e817b40945ca4079834e082405e85d700f2069c10482df0a72155c8ff434b83ea2ee216fc63f0c862eea03cc20900f2069c145c1f5176d0346212927e80f3069c03c8209017b07d45be407983ea082414586390376069c18c85690c420f4438f8079171e0c4419d83f50136195c1a693f92576073c08883df0fc21e349e44079834e08242b483190c420f4438f828b0376034403c82db05be02f203cc4e70c7201e4095914307ce0d2c1258538869718f434982de80f3139c2b483190c420f4438f90df0c7206ec15980d300f24fec107c10f05be092a068d0df0c724aec0e780d102560f7c1f1802101a6483a03ccbb90a96126c5dd846100f20fd40a98171041e2ea219ecba7067a08aa184c71f01590a2e0d3940a84c711143c7930083bf0a2c83e416f83be05bc72f41df82de19ba0edc70717f1069e2f081a681b7100406d41a7834e076c14a81df23720e041318309109208245fd4309841231da0efd1b90056076c463829b0c7e0d2a0edc35b2372069c32e834f058e076c1ad91b903be098c015946906122fec5f88407061e036a184c209109231da131c2091849077e6058c91109230ca0edc309237215a4131802a822f437c08b816709fa077a08bc44703b647f409583fb0c0e045a184c35b04120c246aa93030d910d6e14a81a6863b17fc67842b581821aa2131c64101ed036e1ca80da834f18841008263118e069c5b5863f017a2c9a0d3c263034e46e41ba41a7918e0a6c2b9863f25d6054c08482b5034e23e447f876b01ee227c44c8583063a12942f48e7684c7098c5938b6f062246e4599426384c63554184c29b0c7e46e41a5802a84c7098c163c5d70535098e1b4946904c50ad61048b3a84c710ac678890b22aa46e45d0802a834f08241318b208213188419c835b02120e2c8dc884482130d6c0fa833919d6110498a82c708a60ad40c58109061218fc0d388b90cbe157422941a7914e08242d38b7c83174c549ea94cb204645dc2fe8137083a0f0c22481a728be00ec05c82970e223d940c593f10f461f82163c33907350ad60fa835b08824c54229833908a20c2408483f50c82) (q (ReplayFast.packedGroup 6 0xf1436f91c300e606cc2f0872c80df01bc94287730a763b340788f3080df0f143da806e818b003c00e84f9029203b48dd843f01e61ca4189842307da0fac97483c50646105c36c8089021e159c06292f505921a84381827104ae031c9c687510bda192407a88dd16323cb40e2836881eb14d4687853b21164284253909281e7003c5ec81e716e9031e08780ed06263c6c07985711a1e1c3c07a80df018e3caa07ac00f0ae214542848f6d094e3dbc298824f03d2411c7bb868b0e5231b2062c01d09f20224087856701020524076831323760fac21f92e9078a0c8c20b9285018a03d42b840c5801e0aac0628f7101922c645d88ba517b2102c1258529258a416207ac00f0626007428985170596085c138825701e603d406480c716322e9410e84dc81eb3dd47b6873b094e3ddc2998f6e818f003c18982ab018e032458c8bb1174a2f6420587290a52417482a853311e2415a079c00f05563dcc83d905b01922c645d88ba517b2102c29440ed801e49f2073d18d250a1eac037407f82be2074426807e81ab1c245bd40d1801e2ffc63d8849185103167b580ed20f10266007857e803b0b1c003c007003a025c20e9024812f001c8dc800f012e00749f680070376062c2bf4097801e00741e1800727da04dc0dd92e727aa45dca2085fd0c02180c2bf8291089203d48be80dd23e20b141ad401d8bce007202ac76b02110076007801d000e46e402a8c3f012e31246d68149066a31445f68c550c4a03446784055800e212c02a4091801e10345fa8c09181e1dac3128108803b001c4258055003a003c0038091022e41240f9831b17620e542e284dc8123001c8dc800f081a41240f98bb1179a0c6c073407f8dfe017ea728372803b003c00e840d000e15fc015805518b60ca402c8117177a017c47c8ba129b9017e21781b70892168c40e885f0dfe0a1c06087370cae0a4c1804059801e2ffc18c857f18f619d40518e210ac238bc3cd89010dd211dc41f8491053252143cc84c900bd0156007857f1ca2001a00ec00f000e01fc5de840d0afe3944a28800f18b6112471088f9103a1bfc06087372381001e2f3800f000e0154115931522ee30bc2fe861b00b22e648b582a5003a04ec60f8c2917c630dc3c18f89080e1c34322824d0fa101660078dcf186215cc32381f318520cd461b811300b204c460f4059a2ee180c1e18137083a06ec19691ef08da0bb4274805880ab003c0038091018a36b419a8055054a30fc6288c55013218946788bed01a3242c2088709258101560078335031a034498a93d5013601544048729179a03546324055801e51ac5ec8c6d00aa3252068c00f187e2e9462a80c90e521f52062c091018a03cc1e19315003a45dc30d813b020606bc203830f01ee0344084d43f0f8d040e007931518f606e45ff40f3818a001c00782950132313c4248bec818b003c003809102064f5404d841d262a073406281f317a22f3400784070ac2177c23c85e9178d0316007818d05f22ef463d842d00ab032437f881f104222348aa8807108e1fdc18985610e0e388408284ff0eaa0f3c02a82e28123001c1db809108320cd49bc843901e651a40628137065a47bc27482532a4903160078dad174a3154628862510120ccc0624091a8d2003c00381030afe107409b83b7065a47bc0dd8d4527aa4c540484103801e025c62440c5aa062fb204bc00f0395001e2f3800f012e042461480c51f120ce4aa2840d000e02645f18315052a040c6174109801e025c6d68c31066a30dc062831d183d03de0078c9528fe303a068c00f18ca21245fa40c5a8d2001a04bc00f000e025c226857f084e0a5491892eb207e054c060830f018a45ec068886910822134438877b1cbe1c7c95283cd001e323c8df8c0681cf18a41a74097801e103400380e70afe36b4a34809701ee1914678890b22aa2e8414a810881ef003c04c8c0f10920a5464a4097801e31b404b8c6881cf003c14a833518f6212404c8bfe818b003c632884901322fd2003c5e1018a001c2f3800f089a103419c842917a22e643b58625061e15fc3c8917b1762039c5c3832503aa1c246f493ff1bbd039e007878f088a451419d8bcd056e0dec2fe8308818b07cc003c5e7000d027638481da800f003c0038bbd173236b419a8bd117b2025ea338ba0800f003c0898647012e30a44f58dad066a0f246188c37174210dc47c8901103a454441f8cf11a2a4f6460f877b0f021df4390843901e605a418385fb17c6039c3468c2f000e057406281d6800f1c24206809d0ae61abca4283d9000e056c08e810a812f003c0db80c90866025c6d6857f062646fc5ff82890e12084440f88430cae1bfc0a34097801e10cc0648647036e103407b816b066a0f2404b8ba111f220748a886ff02da37fc636416d887203cc183816c812f003c04b8c9682db003c21981b711f2241440e91511082075c0a983d310ca0a246ff8c0e82d7003c206857f18fe0e0c5ff8ba105121c24108820c828f0a7c62d40f7801e0324323840d01ee0cd48a28109174223e440e86ff0bf631b42a18c648213003c64b8543191d03de00780c9081a15fc63f8313174223e440e86ff18b6451463d856123f21c7c13140e7876e05c41239400812f003c3928c0880f3032415d402b8226003e104820100f2003c01591b908c900ae1038097151a) (ReplayFast.packedGroup 6 0x510c026817706320a74056841103f21c7c0b6837b048e14ec31c82b319b2469493b404d8896196ca2182e904960a7401582c1082207e40b6804d053e156c100821500b20342026c02b0cb6112c3de81bd0c6e013406884e723be1dfa026c44b0cb6510c975903f019a16b4026865b0f7a06f402c816f05660454a8942e986a20264463829b000e05b491882c125d6054c225865b28860a7416a832511c20ba438f8e5f0ef603841a9836504010d4e216840f036a0c641948353109e07541bb4353865210b40da953c85d3026491882c1085a0a24463829b000e05b404f903f01820c6417493c310850d468dc813083a3109c14481d108e90cc620d83310ee20d6219dc33b06a20d4c29b434f93d234f21a5ce9d1d4212c4751433d8f4a05545e5433b86a20cec25984a51de10cee77284ad21cd089e11387fc866b18048e2431f88320f6a18ec5750af6053215ed443042905c60b8831d02e2174415e831f164e147c594431f8bb205c215ec2bd05af2c7c16b8b0702e207ae3f481ea863b179c53c42bd96420af41028a7885af07b453c82bd8bce05c2082c0c102090aee12781e7059108c60d594990462521c12942a18c1a081a149c14903ce0932120c1ab03ce05c2118cdcf0822526411893150e120abc41f89010f92189415281ed056d08c6208830105760abc31293c683eb07d40f38709035507d60f381ab013e553c64d413786420c8c0fa82e500561f9408b8137027603b40fc918305a223e46aa9151053633c4a3482ca826f004417181ed05a2001c2eb813683eb08c419183210482119c0fa867501762f7c36793e684830c8419187e90c664dac979841908ba46dc0fa824084631fa43848323064208c4008845d0cea02ec7a586cf013e2cc2118c7e90e120c8c118841925e64dac31991b708ba090633a8fd929963e2ca9d80e51e2108c63f4832306421174384867501763d2c3678b9303ce2cc2105c631276d07d6384870717bd062680490cb03263f2a011c0231f221b1208ec7091649030e3838709170101463f2802a802300441818231018610f4008865500a2355416b801907e205fc15e82930ab6507c0fa40c380220b5c028823101860c0c084c11d1092044a061c05100221ae411880d90606045a028c0110d7201440e486e680a3030c0088d5505ae006432a843d28861ae40bf823100a204241508241060219d40c480cf0416036418ac2cb0ab608aa150c45900550906008865507e208c48dc829880a3004421e865523fa0b5c118805104821dcc2ea85708483030c0088d5505ae006432a83f102fe08c418f82cb0532156c1f7822a81871ccc008843d0d72194406181c9807a00ec9c240c3818604261e3824081870044118952f05ae1ae421e86510182355400c8459060219d40c480430baa15c4061807d0c4e0422061ce9101f23bea008c29b000e030c8e988050e660c5420c82a10cb2148c00881c8862b030c14d8007087a10643c588b325921a448fe40c3887a030c78c422f85a207341af82ec81870a6c003817702f640f414d800702ee05ec34680190462030c9c28219257a0ec41808675031306240d0819d1d49030e1d885fb062a09540bd829b000e05dc3468019018601ec0d0875c818708c414d817702f61a34117825508320c5421e845f0cea0c0422d8007063a03e4061803d1d210c7677d803d04ba3c743d18472862b05ec14d800702ee1a3400c82310bf60c0433a8571018614d429d84a3004e012c01e804900560ec43788281070a1eb41288315063a3c2c76d8ebd1e061b1c309431d8342435485c8f5921890c5678681a121b5004621e946f002247f20f1c44303c63c62188d14502a104fe8a29268804b1bbc01240958f7a0cb40c6815124c204fc20e92eb207e078c04a8e32861f16fc36887450e9a44c2184c52b0c310c161f09430851f101c9d340a78c5e029a007c00f051d0ac600782b08033003c00c42ff801e0bfa155c00f05550c0600791e685f3003ca3142f1801e2a82176c00f15610b960078be285c7003c5cc42d1801e2b0a165c00f183d0b260078b4c858f003c63242c3801e317a160c00f18b50af60078c6c8577003c64742b7801e2f42152c00f15f90a7e0078c7e8533003c6184293801e325a148c00f19150a2e0078b7084c7003c58c4253801e2f32127c00f176109360078ba48497003c5734247801e31ea10ec00f18e5083e0078bec841b003c6274209801e2b3a103c00f18a108060078c4883eb003c62a41e9801e2c020edc00f15b507360078b048397003c54541b9801e2bc20d7c00f17e906ae0078b868317003c6034179801e2ffa0b8c00f165505b60078b5682d7003c5ba4169801e2d820aec00f1301056e0078b688293003c5a04147801e2db209dc00f166d04de0078c348263003c614412d801e2f6208ec00f1929045e0078c368227003c607410b801e3232084c00f190d040e0078c2c81ef003c60240f58522372c8c840f38b424baa073c00f185207fc59b40c780d61282062c04f003a33dc07d800f009e15fa037c00f16ea07fc642404f882e0c8c27c83c523764ba49ca814907d20fac0378223206e0efc1ab914701ce04b43d59481270e013c36b406f829246ec21f939525d213e4191801d01da0c4c0798729018a01bc07a80c7060a3dda07ad395078a0c8c3da8282818f))))) (q (q (q (ReplayFast.packedGroup 6 0x12cc0344387896201a21c2c4af00d10df6256806886f312ac0344375895201a2148c4a700d108562528068837312dc03441358c6a04d2087c10f0371025e008809682c708540b140ef81de1f5a120c4d7052108be1208cf6840f0634103405b80b608ba029c68500a504be2e1812e83ab10440ea41df8672077a1acc18f033a3fd2181c633209600f448441338ba2005c181813306060074931434b8c4a18b40a3433b8e0e2c4a187c5e700550b5e8cc9268858717643328661202d0a4600c85db103109ee00885d1063e061203ec07d00d109be2338018847300742f4823180d20acc05d8675060215c42b38f40843b0c3c36882d70da21d043a390a4814309bc0504207837606f492c41d1833a065c7cc41b9a1ae432c3a2907a80b3016403441438ab201a2087c143021e41e20a1c74d0e86433a08fc069040e3e84308410f8e8241fa077c18d01dd042e08f812117d5016602c937f1da612b4859410389c60cec03440f9818a0c9207bc47900d103ce38481d0814f06ac208803305c60a2418680a7005603cc46c87e5049e20ec1ce812c812f025c1718137087611c204bc1ab012e093c1868dcf056e1044312816f091a04b204bc1ab061a0e9404b8217046103ce20c80f305120d32079c02b0e120c6420880a70832236441f89010f9217b48bc87e5026e1a740964097883208e4196814306b21db48a485fb056e1d8c1838137012e06aa053c09b2362028a04bc2890fca04b431294b708221c2439480f922b101a60538097043a179c05380f300d1029e08180f3014e03dc0fc81b8820703dc3f4837701e60d2a07bc5e70056043c3f480f3014e355408182c301ee0a448c188f922a233c43f2810a81ef013c07b4103820605fc08741038fd2013c07b80f3014e0a443f2810b230623e48a886d5020604dc5d583e12a52043a079c37d012e0874079813d021d03ce04b80f306fa0872079c3750fd2025c637809704f6025c087864f1012212463a8bf701e633221bac09706ea0de41ef8fe501360df46378c750e0e16a413dc27b18410de61bc837d8022043a1bcc375012e31bc63a810f22da030406c862718410dd63198097090219344e5866b0e02007429d8019207e07b45da4097812e175c2268069040a0dd4158810e812f043c1ba844d012e01a410282b1827a006204bc44d0536025c158437788ba00621bac44d021e07fc1ba80a7000e0a44463809886eb08140dc436f8f7609ac97d434b83f2029a158c1ff014d02860508b3e840f0d2c1038fbb096e3ef2103c4b509663f2a093c2070396082409382a4840f0ac4103814882d32eec0f28b54814f0dd45a7816906fa2c441bb816906fa2c441bc8b5f014e2d8c1c28a8326fa0b0c678890b22aa2e841b7438582d20de45af851f06df17645ae40a786ea2d3c0b4837d162236cc1bc8b5f23ee0dbc541851f014e2d721bec1d3021d0de60878375169e05a40bf82c31aaa2a0c1bc85c916b90de61ba8b4f02d2156c1bbc1eb16790dd6226806906df179c0b442c385860dbc62b810f00222d1c0fc85e715a90dbe10281ff15aa00745a343698b92121a120c24106cf013c93443658ee611643ae435fa37208aa11cc4150ead08b6144830d269502fe05f823904590cc6111833083c318cc8259143285e01940f0435ba5d601b481f435786ae0804202814886af1004205816c86a7016c8b2822e85670284159818a86a30934008814881470acc051801104a50d3621c83b5026e116a112c22505010d260a8916b19ed03460688349002e498a1a4c09901a20074099c151118e33da068c099070e0d3410080d10c72054467b80fb809a03ec0bc40d1870e0d3410080990bfa04cc04b926306920342099c15119ee18ec1e1903f01a21ddc099434d869a00740b683510bc218ea1a8c635053e049c2b9837c869b092c28f829f0c6e05421a4c41b04460f04062824b24c602543e0433d867a1e946314327832a3a9218ac58b02950ba6384820e85af427c39e90a0858318c4273839e81a346e406842bd88321af2159c0a3013e056a117c6cb10fd08560cd81951f39058e753818f1d6d03be1c58375167502be788873b1e2502b6317933880b342d486084a91dad005e05680110bae19540de80990f7a112c02c80170692058c27386390d2616d41a680ef29fe15e405780aa82c7081400c40cd88960262056c17f019a058c0ad8215015a08bc181816a845f540448087f7045246e409d42298ac21ca42bb41638bae03340fc8018819b085420680ad087a058c2eb81bd05b646e4114822f174223e415986b9065210b42ad8651039606d4066936705da0a1c20b83232a2108be16d82a503f2051a114c2d1062a0a6210ac1630bae08240fc8148840f048410340a18142028c0b8416382c60c0c0b1844b0bae195402c820502a20af400c41638bae026421e80110d7246e40bf80c10ca20acc17482c1042a10c420a83b904520b5c0da81f905da1ca40b1840f013e0a2411788430fde17b440a83272742071a16bd14b060e0ce416b82890d5217b4208816e85d3507404c42c1827607e416842b3859207e40ed421582d607e40e6416f8e120dbc3e440cd881606d4144809f10be204c173405982fe0b0402c80ad8132231c0a84059809a05e41f7801d0402092c2e6855b053d013604c82e90496112c32d903f25d6) (ReplayFast.packedGroup 6 0x4ff445390a711ba1dac3a882b70bba0e6a043c13705c606ac20483390632026c01587e5010e04b438490a520fa0d1485394b70f56536c3cc83d50486096c128860b049e1e0c1cd854b053500ee05e8137078e021c17181ab063200ac384840d06721f9409688e30076335413e82850486096c12784310c160e6c2a5808905361e14178403b810e145c19c88e3017a04dc1e382e303560c6484d803b0de20e6a05ec137078e021c171833900561c7c05e88e30a2e1ed401dc1ab0632000421d809b050a043c01d8345296e0a1c9b68605253902f638f81ab0e1202dc18c809b0672035c06e8875008a42249fe823327e6429c339909f043a1dac2b582b7017a1284148909081bb1c2418c907d0e3e10340159031068a429c3e294b70f562404143909f050a201c9b6874100f60412043c2e3087604dc0d583190e121034129867520461584477949906f638bc84c8287042e1c7c3748571078e03740438284827346c413140f5881a04b402782f101ea497c171831305f21ca4305839b07e6152c15b8dbf053503d620b82531c4224043fb8229026e0b8c07a8504826b0c340b741258592055413140cfa11a42541ba8ed0806b3c041ba910a801f003c1378019027e10f432c803523f9003e00c800f0c6a09bc17681e90272191420880350e12474c934813905da46bc04d869d016b00cc168400f84de0bb415280b500220bc413781390f9a0bb401a84110c4a1c243e4833311f20b448a88d150ef61a3c00740b584de072c01a81cd05a2369c93440b18036003405a403584de07a400c8035030a0bc43238071039618e48a28419235e0bb404d84110e12071434e834c80e3079c178403584de07a421e91b90cb20b448ad80350022072c0e6941d05d900d600881cb05a203041048035013607140e682ed082e0c4c32286d50d52242c143915519361c0c19182ce806b00440e582d1039a0bb406780c1062618b420981b502a600640e286450daa1ca4354890b121a0a3440a915510a20b9c0e38c9b09260a9409280710e060d1c0ed8135006a0ec429d80b11e71073604f8226838b071409c87e306ed04e605581c505e200ac0f987e5049502ae0e280190156073401587e5062102ae0e681fd207e0e8c29d80190c7240fc05586bb276e04e402395268157006431c903f0a8e0f4405541fd80a205420e6d03f003218c40fe853b0fb507160e28ae909ea095455182b1039909560e281f315d1089e144830d0d59071613781cc829b4e141c7814c83630d0c7e7412b8f723aaa017c06b065d00b6074804f005e0c1c016831908760f14302822e81d300bc0314007800e0a6a06fceeb042a3bd2065d0f522120dd477f4063803a33da030d3150471017601d803f0609015e8bf82a8805f179c8dc802d009e0c6c1898130805b0c4c18c82e480034104817802d0002137c26384d11d7240ac8148057005e063411384ca805f00b400084df1d72131c815805709a240a4820902f00ba00bc34c84cb00321ffc27783a880bb03c4072819b032a3c941ed8f5480030174000902b208240bc00285472065017601680012056133475c800501d23d52000c05d20520014820848f0206037c0659041205e1b0c016808906c204ac46791b3074a3d5c792800100c2018c9068fdb203e13bc12a826100323e7c0ce9026825741049c8902e81bf1754016405d805a410426c80df050900b6820902f005a06c4814812b000a0de40dc902b00ba3ae2095c12b036240a42898f25038a03c475c41c5836240a40958513005a06b40e241b1805a175c0169041205e0e7475c8291205606c46b8827c82574104817812b1d720a8c8148291205600b40d8806b07e246f2154cd7107190a8e016812b1d72178403b412b805a41048178385073a06e48159029000a04ac13fc5d70bc904ae1548d850b2216242988308805b00b4820827f208240bc0168eb9037200141ce9029070a40ac1548d851b6e35c47ed85b70b22143c00c850b07b900b6016902701bf1edc81a402da08240bc6c2839301be00141c38379205240ac13e86e5005a1ac43a3903081bf4104817812b20520a44815806b285e3c9429a80df1ea904ae1f383ef0546144c81882cd02563f6c0cb870905d904ae28785070a260aa46c285b5025607121f3d041205e00641fa902b052240a49a383e687eb0e4c82081971fb6203c1f8c6e504f90fbe1c983ef000a15b400c8197033a3f6c1018f9e87df410481782a91b0a0e1c1bc9029205609f46b885c90b620b0403b43e7833a3e7a0e2cf251f3e071428892bb20620b343848170875346cc1d443dd83223e7a1edcf9f04aa3f6a116c329081208b21e7c5d90bc64eb21e6cef909ee3a3a1e1c01f222a1a02187c1cd03da04b215ec1f906a10ade1e18bb9057a2f4ca8a8b83056e120458a809f036a1934a748baf076e0f1c3f48463091a04dc5d1842d06521c240a742bd87862ee41e382b70fd20af49c98b82857b0adc1e18bb90fd20f341878a9d078e104438481f9162a4bcc31982bd013619ac5ca863d0d390f361e18bb9078e0adc3f4855508c60c1c09b8323086a1ca45c184110e12182a1e1c1ff040a2c5400e8a9c877f1b7489643b7882610440b843b396161dac58a43ab826602621d4c4a308f50e9625187d880d312ec034439f897a01a21cec4b500d10e6e2b380688717)) (q (ReplayFast.packedGroup 6 0x1e4a3b809500f201fc05e87cd0a82013410280aa817b48c403cd469012a173405e803100f207e4007407980f202f60088098812b00ac05e87eb076a05fc14d9469017a1f340e28205012a0a7c28f8200809b01340bc40bd802202f40fc817f28d2003a031c06324c505b6931805122960c3c21d8809251905ae3f2812c82a71edc83b8fe70b4a1e8c841414f829e054a068c01101a2073c008903f25d603442a740e780220c8c043408183f208145a8406f8c624b0a00dc16b00c6005c8dc829505360c9407386d5010a020434b806f003607da0b5c31105d6498a0b4d103222e0dd478941619d363ebc1ba8fac82bf00640d0819d1dde3f0c01e935482bb079c0434035806a43da0add0c506ea42e20aad06506ea3b1201ccedf1e263c547768ebf00b600e41aa4153a1e2441c1ba8efa82a3402c0ca8efa829f053c10a837d1dcd053e874838b1de505260b481ef03f62c5a0a3cea306f23a7a0a0c14702820e2c1c38ed8828f42d476b839d2195050676981b9216d04ee0cd81951f963e641be85bd1f8904e6804838b1ff504d63dc835c824f049c10a837d1dd9049e77b838b21d904961c3839d1df9047688c838b1e05046e1c3839d1df5042e8668edb071642e2082c1710e16047207cc0f90336063c75a40f9864e3e6a079c4c106d2128206dc19b1dcd03160858170817f01dc06280bf222606340ce836501af081407740bf8f3e01dc2428673018a02fc0a18f0103220e1480892192215034e8839219201502fe0628077222637bc40c879f033602fa062c07710320634093807d018a19a478440c5831a049c33486650cc201f4242867700ee37bc0a580af19be33740b1852d012502fe1e68f02816f0f7c8f6405f86ea3b7a029c1ff0063014c0b6815119ee03a48dc813b084e00c40a4805f24620b241ca85c50bc2051a02fc05300be01e4164405f82d6014c0b680e900bd00c60298151006203140b8403180a600c4164807919ed01fe0a8923119ed01e632c834880bf036c06b403186c6014c0b6803107320e540e58149013233dc22580bf01f23d3c0a040318e12014c0b68317084a100c0ae82f3051e21a443585f11a32189442088a722aa1f14018805f027603cc144859d10be05f4351832b0e461c9c11e405f80a605b402f81f3298a098a02fc053013100c60ae805302da00c409d83170e121094147834b0bc2200a018c3170e121094179886d0fee1d3c201886b22aa1f14453828f0be217bc434811b01e60a242ce803110be1a8c1958221104a12e439186f680a700ac3f28053060e017c09d816b00f201fc0b88289002e1964145946f0c8a0ad203fc32300a501e6029830700be04ec131822f0c9201e2029c05100fe0e4c0b5805f0276034c13193db12164544029814922960d9c05b405380a60b2402f813b085a0e5c3b781cb009e05c2069c07f072605ac02982c900be04ec216843d08b6452c1ff841702920c4c0b881d50be204d203fc16b00fe098c21e914b087a0524206805305920ca402f813b078e116c20b831302e2372415385ed026901fe0b580530592017c09d864900fe4f6c4888823121e211c1ec81d3085a0324117830b06da075a03fc07f0292074c02f813b020a013c0698170820b01fc0a4816b0c92074c02982c900be04ec0e58125081a37fc0db842d1216243448887ef10a2208c1b982dd068101fe03f83e903a605ac02982c900be04ec21683bd08c64f6c486915110a202dc02781cb024a0dcc11a82231be21eac13e40b787be0fa40b883b7020901fe0e9926903a6017c09d804f233205c4069814880bf014c16482d5087604dc09c80b711f2241440e884d08de052419491b90556098c2178865050e01fc0b5814f03960e5c092805f068101fe09c8053059211bc0a4832923720aac05b890504c610bc432828711f20b5409b843b0fca04cc231828b072601fa0a7c13900a60b2405b88f922a233c42eb828a827310341db83f9029102de05b8171009e46e493440b78e1238843e287c902b61d8c2f6834b05aa04dc99f8053059246e4131842f02920ca416a81370e1202dc21d926900560c641e487e508b605840b583e30fe60a2c0af8cf1046e244411a882327ea0bea087d0cb216a0a4486040e38eb21eea06ec2911da9035e00b828a80a7014c05e88b481a70a24186870904c610cc06b405383960ebc21c80e301ba04ec81d917907c6014c1218cc505fa034c0d286ef0f7d037605e843901c60b5c06e814881c700b405e802b009e0edc0b883af04c60aac21c813708ae10cc064828901ba052419681051082217c07183d30c8e05d414541058e1220ec47c859d26661f12071c433072103760278171051202f41318433005a1c2406bc2ab0422242c9ed805102d502f61d680bd027604dc06c8da70486453c662817b02ee0a5c010802b0f421efa05ed47702d6005c14586451bfe242c453872906264f440b8828903e21c2446c80e31c1d028e18e8212810f06ac0538137039a098a022c3c7067206ac18c802b010e1c246ef907d0146429c3b58345067e0adc00086350fca21d4a0381ab0812026c02282f9029d028e0d5870908121d8c3e28901107e028c04d93bd0089028e0d583190e12021c797809f0271021e0d5831904a6028c3858f2f1092011609b833903560c6404d80bd010e00043848045055e) (q (ReplayFast.packedGroup 6 0x3fe23f800081fb09e400040fb865e000207ac337000103b611d800081d3117400040e7893e0002070d39d000103567f2800081a34bcc00040cda0960002064d1cb000102ee3318000816b198400040b38b920002055c5db000102a62ec80008147174c000409b8ba2000204cc64b0001025e3178000812b193c00040918ada0002044c7e30001021e3f48000810b19ac000407b8cd2000203cc667000101c6332800080c718cc00040618c62000202ac5e70001014e02980551dfe0e1c7834055873a0e2c88f4053a1f63bac0dc90f480a30de41c28efe809f3284000404d83f20412022c0010bc600a2021c6190b160e0201dc1030f6a00d2019d373000100c614d82050eb500b68db800080571a94000401d9ff2400c1489008803717048b840178fbe0002008c5e30001002e3c4950e800f3e8400492d68003001c00880330002003c00c81c5002e0bc4324800b006206ec16d82a5174223e48a88dff0169002e01980708003001c028802b003600ec005800108aa04dc0f38f1900c10006003802b00160f2400091790f460e82000c01d0036002c00383c9009e00b401587b5000206cc142821700920f5c0fa40018056175c14d87ad0bd2006c0058007079200b400881ad010a0f5c021837104ae35c4000842102a5010e0e182ba803b1e8c015401b803a00c2005c0070792013c016801100a2006c33a8301007600c403d800b1d9607240d181de8077001c02783010cea00b400881b5038608c415980bb1e5e04dc08485a90112079c3698729015608b40c5401b8bc2004419c8007003600c40158051009a115c021805303ce001c027802d00220ce40d58045056e026c9ff803b0ed63cca029c40b00a2074c6aa91b9012a0a6c08b82990c5a0152021c031000e013c02980611aaa010c14d4061809e0182026c0110672001c00d80310792013c026919b08b610ec076805300c306ac04d822680a7079c018404d80220ce4003801b0062013c02881370bae0a6c0ae8043802201e40e68090803710646d680a8800f001c00d81312372018a00dc063019a026402182d500f23d3c00380110066092c1e58053121623741ad92eb02ce17a400d871f0745006e1cd8007009a004419c8033049600741ab80e906f61d4c12386e90d2e006c112404385aa01e47a7804280a745545d085e1053d010e003804d0066092c1e58599000e00cc070824a8023001c019802b00860044125806301f61faa008c0430066014c008846f05a10046029803300c20bb402181cd0062004404b80b3019210fc0b840618066014c00c800f002e04fa029c043009e018401881e700a607340d5808711f2124c3b182b8810f010c02780610062079c02981cd035601e40d7802b1aaa0a6c8a88cf10fca044a029c3bb026e51940a282e28087001c01982010412013c107804300620a4c0e6835e8087001c10080330412013c174820f00f636b41508901107e010c115843b07921812021c04f041e104442493bd01360832003c033005611343f583ab0f9a07140038052806707e40188087006607b40fc8031010e004401580430536093c051816a816700bc8a540a3802252743c282b71b9e0932043c1f900620814031804d083e034404c4043802e063493481bb038604cc0f6818d00561fac017800b008606ac04b8319057a05cc33a8087049e10e43ca83b10b9a0adc9ff81230ed63ea4767803d0e95021e0f6855b05b60ada021c02b02661fac01781ed0376063402182bd010e18e48c380b324be05ec07a8703047e0b3402480a2810f06340f6802b02661fac0178043057a04b4129950112021fdc11482e3005604cc40687ea808705b409f8252806711b4017c03300f609bc0f68087006601ec13780e726d64bcc240800b00220c7c09b83230536061401780430fd23ada021c159176603541cd86e2805f0c8c021802e81cf1744019402faa824d54017808a81833adc0cb8ede814f065c76b40878bc600ca03dc5e7006700740088323024e05e4073400b8066002c003817502fa003a019c46d02ea070c008800b000e003c01982ff030a03f407880ff01ca06840f6819b010e3e3c7f38f231fd63d4402183b925020d4428b8044806701ec0ba800b000e003c03e86f105ea177414d8011038600cc1a8851f056d00ce005800703da003a005c5d70baa01f400c914502ea175c2ea807d0b9a0a940088625006608243b582f1001601ec17681c5078e00ac3d687b506320ccc384813705a2429c142843b048900ce00c81c505e204fc23782ed06664a32005c0330bae029c07e8175020200440c0800b228a0c8c00c807d033606542e586b31f1d029e0ba80a7262a013c11c40a7877205d403d80a706464b4417a40a7802211bc94680c1014e00440bb4101883210e41d694f322f24f442eb80e70016314c0f681010031002e008800b0ce206ec0a6924b02f63d7a0bec1ed01cd05ee16d86b282f304dc0bbc02b0fca05c20bac1750bce09ba0bac5e300f905ce1a88087008905c6189830f03da192439481f105d9049e09b80c9010d02a68d88f5f116602a40868f1d004205cc0034035824e00d20b7c1a11d5902f68648019034206740cb8ef71f92080c803409fa60a4ca204dc09b013e46c401840ab84a601e4163409585c601e4165407fa1b242fc14890c880bf432402f90be80f3) (ReplayFast.packedGroup 6 0x58604380550136003c36680a90296105422f83ed07d20044074850b00e21e9c3ce94cd203607240bd4105810e118c0088055064602a404f809b00aa474c00780910cea03cc0828fb482bb01c405a90470352007c0b3812f020d056e36680d302c206847518e9d05223a7a069c04513d2034a075c0eb0275054e8b487ba81d703ac2c98191033e0df47f941519d660de475840eb827603ac2c981931d660de4757414780c600a4089814f019904ee0a3813b1f8a0df47e540bf80323b2405f8147027606847d9414f808e143498b84d30cee024a052c01901470e6c05180a481c3054c41780e0828b18642c7812f0f7504ee0a3818b03723f0a028c051223e3c1c1be910e827305e45b7411d834605b208dc16b02720e740dc8ff8821f0cb46b8924f288d037606e8ed282170df41c29008820f06f4810852f02f903e622f84170cea03c6026800681d73b5c76a83791db1038600f80950109036e08780db042a0e1c86140dba16e0de485940af80c20212055c171007a432c0b881971e3a4022052c1731dad028e0cd81a11f61001e05180ab000e053c05288191d12011c02740a5814602bc070837d00fa393c003814f0b12029406d80aa81c302bc05580070146053c0528e3925e216247e3819b01b704b40a240af81561ed478840ab8146001c0558ef31df60de478140ab815606e41be910c815744641c291068147001c05780db034a038404880aa812f011403880b5268e012c2cb85130a0e069c0be8677012e0444051851881c301c405a80a5031a066c07093470b2e144c283809702f903867e983851f8d036e02a80db000e02bc07080e581220062070c1a10f72056a06dd31f015e01ec0788f4a81671aac0488484815f01ec78840ad80e202d430c81ab0dd619dc242409780960444484901a800f001c04b80ad01663c0c03d8533015d034e038807501b607240c680ea81670e7407285351f0d02b604b80070236047204bc09700f63c440038477003601f40554097812e0e6c77d4097800e11dc00d838b261a0544055405b8f6a00b200dc06101224eda003c0a50036016c003809102ba139c04c80610cf213840d740078036001c02dce611c3e1aac0b240078036029404b852b015a038405281b1020e14d42998d710bca001c07c805a815b025c29a80d301ca3dfa055c0550031025e04b80d3003643e49868ffd00aa00640cc87b90215025e04c80d3003602940598097015a142c40c813b0155025e05285e5012e1e4a059c107003614fc29e80b31ae217940038595268e016e8268f87226241bc8998fd300b6459c30b40b381a6006c24e921901664d1c05588191fa60644809401b8036034e0698ee683630b8404c852b0b1903e604c852b06fd034e06985bd03624d1c07c80aa8363034c2d88ccf014a04b2069cccf014a06c46b88ec3199e029408393470bca3af475280970b2a162404c85451e1a186474a86170a7a20941a98f0a803702940dc801b036e070c6b881b3020e4d1c2f280970b2a16240e48fcd0322034a0e4c0990a5605f2069c1b9091e02947279069000a449406985450c2e1b747c08825224645946f241b3814a06ca0e1c1b7037216f40e1809102a1070e9a380f8836f06e405280ab0122393c0db85b1025906de05280ab0367024472781b1835e162409641af809e04b402393170cee19cc10d851881570064055827e803706e4878807b003601540a640db80e202d444b852b012205f400c80ab10b9006e0388e1f014a06340d780db00363efa0d2c1a521f23b9c1c290e8834b06941ce82911de506be7fe81951dcd06b626c807681e7004400c819703423a640798f95035e06b2079c019032e03cc0d6cf9700f63e72079c019032e068474c80f3035a0e1c0e8809b099d03ce035804101e506be1bc821503a2136c7c941ad832e3e4a0d1c1a306f20e1c7dc41a39f8a08547de4147828e3a82028c0511dea06e488440df87da0f9422f82068197032c06f838b06fa43aa0c5c38506f23a820b4c73f02d106260d18189031506ae04b80b50b1205f20d2d10d06ea3c0a0d1c189226d062e89e8743215506260c4873b0e9242b20c4d1390e7e428a0c0c85d02f905fe1da878a82f705ec88890ed073a3bda0bdc17b05220e14776417d808a18620bdcf0906ea43f20bccb6b0f062d220bbd001042a4042079c48901e505d61a78018820b030c0f2810482e7067475041719f960674865416d82da3f2a0b5ceb11d5a0e1c75941259e0a049477441158a0650bc006813281d7045429a85c12079006e03a85350035009e03d8026806f077492c402782e60e6c36b86750d360a7402a80a901361edc3da87a30f5a006406380eb2652022c0b8800d004e00fc91e800504ea22fc41591d102be3ec486890b5006e43020afc019033a05ac0af40eb802a019c0b8947d01d604ca0b9c39b0dae01ec02a80a90f6e1ed400c8def0206050490c81a1032e3ac20b8c18906b205b67e1816b85223eea04ec0c303de02720b3d3790872453209ec6e10361000609e800080df01bc000415d84160002079c0f30001054e1e78000816302c4000414d86ee00020a2c241000104fe13d800082670c0c000413185860002056c0ad000104b61608000824f0784000412383d6000208bc3350001044e2cd8000811f023c000410985ee0002080c6150001)))) (q (q (ReplayFast.packedGroup 6 0x16143958b9e807722240a1807d073d00e602a801100560064002800b003e1ec43da803900761ec4015800f002201540548119032603bc15680588077006404a81bd032e00a408b91fd00b2011c18a8271206d00e60058055003200ac0078011015200e40ab875b056e2c3c5db80f50ae604840da862b01ee2efc2c28645112a227420988631036065c0e384f1216900e602a8019001e026c0a4401f8056002c02a80050022036c00c81970039002e00280550056004403d801f0015009600c819d01e5007e00f8055003200140158011004a00e47f98ff106ea04aa01cc07b03420302012c7b1001e015400c820700f60044054827104ee3fdc0ce80f32a76027c01e8043002600541d38133194a02e200fc09b053601ec02a80190022065c00f87a7004a169405e402580f6438a00fc05500f6001401580110017006403f80bd032e40041489014800b00ec002801f008a01c402a8019001e004404d80a9040e002c01c87b10086001c0128131007e052c198804c807f043402a80190056003c008809b015200fc1d3903d030613ec06c8383064a01f4763403f80aa0064007809b01520cc4a49841d013a364c0848522804b1e9c3d8809b00aa02a4307852f09d645c41d38761004900e600780550032081c00f8071013602a401c400b801e001402a8019040e00ec00f809b00e202a40058039807e14bc2769171001201cc98283a71b264a9c05c400b80aa0064008807d0022001400f803b001e015400c82070086001c3d8810d008a01c405a807b0056026c05480390262002c29d91710026002498283a71b260cc405c400b8056004404d805502d2154c067806d04be060c0c381d9001500e6297852d22e23a5c0b48073019e055413580388087011404d86a7269e1c4c37d81308077001400f807b00aa006401d819d03423a9a01dc005003e0044015807b00bd007e008809b00aa411c006801f247a06f401d852f007f011403880b500f6026c05481448077026c02a8011208e007c0de800d247a06a42218071016a02a4132800b0a5e0602002c055003200ac008809b0076019c82381a9040650bc01f801f0886033402580510f621e9c13b804304ca0e6c1c48005009e017409e80a11e4101460ce811c809f01540ce80188097004402a802b001e02a406d80470f6a09dc021839b097e03ba023cfb11f5a08547d7403b802200ac01d40438f4e1ec409a85c704b202da020c1511d5d00be08590050372400a015c0ab0022026c02a80a90056025c01780410122006403b86cc8083011403880b5003e4c5c24386770a0e024a017c02b008a01c405a807b0156004404d80a9005e110c8fe90390082010c28381448087011429780ac8083004405480b2805f00ac00880a901660154008802b016a00bc02083fc805f00ac03d8011015220a404d805505020a14017804324ce1e2c9ad8152808701ec5ed81050f7500be17780e6805700440548829013600ac04a806f008600bc975808919760e8c0d48281260e0a12017c0a900aa026c00880ab0056012c021809500de00bc4148051008e01043c580d1017e47f422380fd009e4a8414040518152015404d80110056010c014802f262e121c0808061012a14343bf8447251e03f2025c095005220a4025859f0a164c5c9d6867700a23f5c28d405180c24b0c07683df206e03540a5404380560254037802f0022015405480f50086012c028406f802202a43da80af103101460218041008e025422191fd2886051c41480bf05021cc412484e70a924a7c0274043a75a121c0f1808f00dd00ae0548011010e034498b8677275a044c01480ab0136015414d802b0f4602ec06e80150116001c080802f002202a40688e8900a245a402a809b015600a408993170cee03742278015228a018c286814f008600cc07583a1038a1e0c3848aa681bb034403189090a32146a015c02b010d0346023804b0199021e02a8086815701540dd81bd010f003c92c402f813602a40088d71098a20a40178fa1050100be00880a91052026c2628d7100123a24140400f810e02ac01780550136003c008807d07363c02062c177200d02ae01780870056026c055801100aa00bc043800f010702a404f839b010500761cd801c815700bc04380550136003c00880a9027e0314068814b01ba0254810843d08c6021422f806107360f840d48077249e09dc06d815f0155037600f9046818b015409f802f010e004404d80a9022e03440a580a500c2021404a818526f2105c1e180c901c21492017c08708c60c8402a802f027e02a4068814b0136004404380c501a6118c00780f926b6097c3dd80dd020b02443b240dd802201540ad819d0336037446940f9812200bc0228071016a026c02a80a901f2408421e81070a5e2174097950f0efd03e6054805501360044043802f018a04fc0078185087203e2068c08701360154091876d03090316231825d02b900be043846300aa0044074802f04d20c8caa080d1020a031408c84150b720fa48a940c5810e02a402a80110136003c074802f08c60c8caa080d1026e474c1838105018a1e7ca3f81f903da0eca017c08708c600bc00880870152015404d800f01d21b3428580450296105422f83ed02c21ec43b881310a5605ea0b0c161010e015404d800f0d9a02a40a5836f08c505960f681f90675) (q (ReplayFast.packedGroup 5 0x2c488a8ddb0d0500060dd8011013600ac00581031ae20a04001811b00aa0504002800f0192006c096800111c6004c029838d06d62a540f98ad28027026c054879d089e4f22005c00b00d6001403280fa80170154008942f000a0184015920a800b00ac008805500320014011800b002601c403c8027005201ac99481970032063c8698fb3070e3eb2009c0450046002c00280550032003c008809b0152009401882070026007a018c019053605640ab806b00ae045429a92670eb607ec586401f804a008c0028055003e0062012c0250f4600b2012c05b004a0044011802b00aa00640058029828206641cd80a6804b004404d80051ae2008c1c680450016015400c800f015200c4063867f013206f40ee854508d64d52011c011004a00a401140258066001400892190ce6225c054847d261a01e43dd8779013635c41118025050100ce031801100aa001490c801919ca03c4012c011013600141df805501a64c3403c92190ce6225c054847d0f761de496993eb011a043c221821e8047004400280990152225c42e805513d2151430c84ed0046004402a809b247e411a011c01100aa0014069930d013601d46b880190502028c08680490041002e00280550032004404d80a90016133c7d08027008a00940dd93050045009e008809b000a3e8426780550152018c03893050149009600587b501320214009c0050022026c7d08013099e1ec402a801901521b3429581c9260a0e9c098875f083a4e6c7ef400b800a015400c802b0022002c08d801f80f61b3406f804500e202d403d809b015214ac0e4813102224f24071400b800a003c0088055015201ac04c800b022a14d401b400b8022001404d806b239e002c008801f20220e1c80a401f8022009c1cd9009201a1cec805400b8022026c0028055003200ac7f8800b1ff605bc03591cf1ffe007c3a08ff8803f54ec012400b8136015400c84cf02dd00160158011000a002c00f87b5018a007c008802b00161ed401a801f00aa006401987b50016001400880828067007c3da87a70016001402a80190056004404d80a901fe0a6c0ab82b7006603dc19e838d04ca00d2019c01f0f6a002c07f80a900aa006404d829b02ae0adc01c87a7000a00ac008803b067a1894019403b80561e9c04d829b007604643da80ff0152055c15b85730c46161444c88ff0e0900ee01d85a52166064c7dc403ba17a064c7e040338ae61ba41c683a10066161444d888904ca016406581990b4a01a2019c119006500e600f87b50f4e1ec4374800b000a015400c800f0022026c054803901fe0a6c0ab875b056e2edc1d0857301ee188c01d889b05be) (ReplayFast.packedGroup 4 0x5d400740078002003402a80110016034c29a926701220064054809b003601c400381650376160400b81c9022208641e083a6801b000400580550022034c29a926701220064054809b003619d400381ed0185002604d8011001602440048001002a128429987b70f721b5c0c44009802201c400580a900aa026c000801b012202d4004800d039214cc3db87b90a3219dc3428713031100360e081bb037e05d49828020801314ac048800d001231ac250817d0ce619f46cc83f70e2d006e0388273018e140c33f800d0252003e28c81c8801701c4000801100aa002c00183c7001e49642c080cd01225502007c0010022015400583c70006001413980b50f6e049c671926723fa4d541ef83eb01221b6400c8675009a0e0c855400b80aa003c00d80e5000202a400887b7013601540b183b50015006e00087b70f7200440bd401383f204e2007c0010f6e1ee4008805502f6135404b40038002004402a80a90782000a005c071016a1e2c0c29317090e06f433b850703010016000801101360ed40d44001800a024400280010f6a03a2001c3a726510006002802b0022026c02a80a90016040c6b88003023600a4000400393d2225c42e8281000604b2000c011013600ac00581031ae2001403080a905020a0c00182bf0002026406484e70036))) (q (ReplayFast.packedGroup 3 0xc002826d04c20534007806b239e0e6ca1782d8801f00740c7811c8017004400087a9000e1ee402987b70f66026c02a80a9001e046c00b81250016026401680e900c60a6c0ab801924b2020413391fd0886004c07b8eec8033000405483bd23a607e41d9401780021ee40038011001e046c3db8055032a0532007c00700021ee408187b70022026c02a80a9001e005403a80e907820f1c07f80191e3a035c08f40158002026c02a817e801f000404d805505a5003601780408017015400c800980c2001c00087b70059001e054805501360044000800b003601c40488009001a001c162934f0dae005c2509305002a) (q (ReplayFast.packedGroup 1 0x1c00087b90022026c054800500121794243850b002a04ec0c7800c800b000c00087b7015203a40d64003800e00043db87b90022026c02a800b04e6) (ReplayFast.packedGroup 0 0xaa00043db814d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36529 : (runProg 6 (evenMask 217) (s36529,get4 s36529 0) p36529).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1.H4 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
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
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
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
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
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
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [12] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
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
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h56 h62 h64 h72 h80 h84 h103 h108 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s36529 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3357,(R Z7361 u64 64),(R u1 Z3 1)⟩,⟨(R u16 (R u8 Z792 8) 16),Z4447,(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u29 Z1501 29),Z5463,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2315 109),Z6516,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u84 Z175 84),Z3649,Z7640,(R u84 Z175 84)⟩,⟨(R u84 Z1039 84),Z4910,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1749,Z5738,Z1749,Z1749⟩,⟨(R u113 Z2513 113),Z6704,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u8 Z372 8),Z3877,(R Z7762 u64 64),(R u8 Z372 8)⟩,⟨Z1198,Z5042,Z1198,Z1198⟩,⟨Z1948,Z6082,Z1948,Z1948⟩,⟨Z2731,(R Z6862 u64 64),Z2731,Z2731⟩⟩,⟨⟨Z559,Z4169,Z559,Z559⟩,⟨Z1396,Z5213,Z1396,Z1396⟩,⟨Z2156,(R Z6292 u64 64),Z2156,Z2156⟩,⟨Z3016,Z7147,Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3464,Z7490,(R u65 Z31 65)⟩,⟨(R Z907 u20 20),Z4514,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1552 u126 126),Z5532,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6554,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R u8 Z262 8),Z3718,Z7674,(R u8 Z262 8)⟩,⟨Z1101,Z4932,Z1101,Z1101⟩,⟨Z1815,Z5962,Z1815,Z1815⟩,⟨(R u49 Z2530 49),Z6756,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z472,Z4062,(R Z7807 u64 64),Z472⟩,⟨(R u84 Z1232 84),Z5091,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1972,Z6132,Z1972,Z1972⟩,⟨(R u56 Z2789 56),Z6909,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u16 Z582 16),Z4210,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R (R Z1438 u20 20) u60 60),Z5237,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2187,Z6392,Z2187,Z2187⟩,⟨(R u124 Z3083 124),Z7207,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3536,Z7540,(R u65 Z65 65)⟩,⟨(R Z960 u20 20),Z4555,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1590 93),Z5597,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2385 45),Z6596,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z300,Z3763,Z7697,Z300⟩,⟨Z1135,Z4973,Z1135,Z1135⟩,⟨(R u108 Z1846 108),Z5994,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2577 49),Z6809,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z503,Z4095,(R Z7848 u64 64),Z503⟩,⟨Z1316,Z5122,Z1316,Z1316⟩,⟨(R u103 Z2019 103),Z6180,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u56 Z2846 56),Z7011,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4316,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5268,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨Z2230,Z6436,Z2230,Z2230⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7255,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3591,(R Z7577 u64 64),(R u1 Z103 1)⟩,⟨(R u84 Z1023 84),Z4651,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1656 u80 80),Z5671,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u108 Z2466 108),Z6656,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨(R u8 Z356 8),Z3830,(R Z7729 u64 64),(R u8 Z356 8)⟩,⟨Z1167,Z5003,Z1167,Z1167⟩,⟨(R u108 Z1864 108),Z6030,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u113 Z2615 113),Z6839,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z534,Z4138,Z534,Z534⟩,⟨Z1359,Z5152,Z1359,Z1359⟩,⟨(R u56 (R u8 Z2046 8) 56),(R Z6230 u64 64),(R u56 (R u8 Z2046 8) 56),(R u56 (R u8 Z2046 8) 56)⟩,⟨Z2942,Z7091,Z2942,Z2942⟩⟩,⟨⟨(R Z774 u80 80),Z4375,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1485 93),Z5425,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u124 (R u108 Z2284 108) 124),Z6474,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨Z3263,Z7314,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3401,Z7371,(R u65 Z19 65)⟩,⟨(R u16 (R u8 Z797 8) 16),Z4467,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u29 Z1505 29),Z5489,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2319 109),(R Z6530 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u84 Z187 84),Z3656,Z7647,(R u84 Z187 84)⟩,⟨(R u29 Z1044 29),Z4915,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1761,Z5769,Z1761,Z1761⟩,⟨(R u113 Z2517 113),Z6719,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3881,Z7774,(R u1 Z408 1)⟩,⟨Z1203,Z5059,Z1203,Z1203⟩,⟨Z1953,Z6090,Z1953,Z1953⟩,⟨(R u62 (R u56 Z2749 56) 62),(R Z6873 u64 64),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z563,Z4186,Z563,Z563⟩,⟨Z1408,Z5221,Z1408,Z1408⟩,⟨(R u108 Z2164 108),Z6360,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u124 Z3029 124),Z7165,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3493,Z7502,(R u1 Z36 1)⟩,⟨(R u84 Z923 84),Z4520,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u29 Z1556 29),Z5537,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6564,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z282,Z3724,Z7680,Z282⟩,⟨Z1114,Z4955,Z1114,Z1114⟩,⟨Z1822,Z5974,Z1822,Z1822⟩,⟨(R u113 Z2550 113),Z6766,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z483,Z4068,(R Z7811 u64 64),Z483⟩,⟨(R u29 Z1255 29),Z5096,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1976,Z6146,Z1976,Z1976⟩,⟨(R u56 Z2796 56),Z6966,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u108 Z600 108),Z4220,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1442,Z5247,Z1442,Z1442⟩,⟨(R Z2211 u44 44),Z6404,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 (R u108 Z3088 108) 124),Z7235,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3542,Z7544,(R u65 Z69 65)⟩,⟨(R u84 Z971 84),Z4568,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u93 Z1594 93),Z5603,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2398 45),Z6606,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u8 Z308 8),Z3773,(R Z7704 u64 64),(R u8 Z308 8)⟩,⟨Z1142,Z4980,Z1142,Z1142⟩,⟨Z1851,Z6006,Z1851,Z1851⟩,⟨(R u49 Z2587 49),Z6821,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z507,Z4103,Z507,Z507⟩,⟨Z1327,Z5131,Z1327,Z1327⟩,⟨(R u103 Z2024 103),Z6192,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u56 Z2853 56),Z7029,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z718 u80 80),Z4327,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u124 Z1458 124),Z5276,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u108 Z2269 108),Z6449,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z7264 u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3614,Z7607,(R u65 Z117 65)⟩,⟨(R u84 Z1027 84),Z4675,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5688,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u108 Z2478 108),(R Z6670 u64 64),(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨(R u8 Z360 8),Z3849,Z7736,(R u8 Z360 8)⟩,⟨Z1172,Z5011,Z1172,Z1172⟩,⟨(R u109 Z1906 109),Z6052,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2628,Z6845,Z2628,Z2628⟩⟩,⟨⟨Z541,Z4146,Z541,Z541⟩,⟨Z1369,Z5160,Z1369,Z1369⟩,⟨(R u56 (R u8 Z2050 8) 56),Z6248,(R u56 (R u8 Z2050 8) 56),(R u56 (R u8 Z2050 8) 56)⟩,⟨(R u62 Z2964 62),Z7095,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R u16 Z780 16),Z4388,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1489 93),Z5434,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u124 (R u108 Z2288 108) 124),Z6481,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨(R u124 Z3309 124),Z7333,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3430,(R Z7376 u64 64),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4476,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5510,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2323 109),Z6536,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3675,Z7655,(R u65 Z226 65)⟩,⟨(R u93 Z1070 93),Z4923,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1786 u39 39),Z5801,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2521 113),Z6726,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3885,(R Z7786 u64 64),(R u65 Z441 65)⟩,⟨(R u56 Z1210 56),Z5063,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1962,(R Z6100 u64 64),Z1962,Z1962⟩,⟨Z2779,(R Z6877 u64 64),Z2779,Z2779⟩⟩,⟨⟨Z567,Z4196,Z567,Z567⟩,⟨Z1412,Z5225,Z1412,Z1412⟩,⟨(R u108 Z2173 108),Z6368,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u124 Z3033 124),Z7177,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3500,Z7507,(R u1 Z41 1)⟩,⟨Z927,Z4531,Z927,Z927⟩,⟨(R u29 Z1566 29),Z5567,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2357 109),Z6572,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z292,Z3738,(R Z7687 u64 64),Z292⟩,⟨Z1119,Z4961,Z1119,Z1119⟩,⟨Z1830,Z5982,Z1830,Z1830⟩,⟨(R u113 Z2554 113),Z6771,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z492,Z4078,Z7833,Z492⟩,⟨(R u93 Z1287 93),Z5106,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2008 103),Z6154,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u103 Z2830 103),Z6978,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u108 Z611 108),Z4232,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u124 Z1446 124),Z5253,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u108 Z2217 108),Z6416,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z7240,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3575,(R Z7563 u64 64),(R u1 Z89 1)⟩,⟨Z988,Z4588,Z988,Z988⟩,⟨(R u16 Z1623 16),Z5633,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6614,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u103 Z342 103),Z3797,Z7709,(R u103 Z342 103)⟩,⟨Z1146,Z4990,Z1146,Z1146⟩,⟨(R u108 Z1855 108),Z6014,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u49 Z2591 49),(R Z6828 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z511,Z4120,Z511,Z511⟩,⟨Z1347,Z5139,Z1347,Z1347⟩,⟨(R u103 Z2028 103),Z6204,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R (R u56 Z2864 56) u64 64),Z7056,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z722,Z4336,Z722,Z722⟩,⟨(R u29 Z1471 29),Z5293,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6456,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7271 u64 64),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3620,Z7625,(R u65 Z127 65)⟩,⟨(R u84 Z1031 84),Z4706,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5711,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2505 49),Z6676,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3857,Z7743,(R u16 (R u8 Z364 8) 16)⟩,⟨Z1181,Z5016,Z1181,Z1181⟩,⟨Z1928,Z6062,Z1928,Z1928⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6850,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z546,Z4152,Z546,Z546⟩,⟨Z1380,Z5178,Z1380,Z1380⟩,⟨(R (R Z2082 u72 72) u120 120),Z6262,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u124 Z2976 124),Z7110,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u16 Z784 16),Z4422,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1493 93),Z5447,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2301 45),(R Z6490 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3326,Z7343,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3456,(R Z7391 u64 64),(R u65 Z27 65)⟩,⟨Z900,Z4494,Z900,Z900⟩,⟨(R u93 Z1529 93),Z5522,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2328 109),Z6546,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z244,Z3710,Z7662,Z244⟩,⟨(R u93 Z1083 93),Z4927,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z1796 103),Z5856,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2525 49),Z6748,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z459,Z4052,Z7803,Z459⟩,⟨(R u56 (R u8 Z1217 8) 56),Z5068,(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨Z1967,Z6122,Z1967,Z1967⟩,⟨(R (R Z2784 u120 120) u126 126),Z6887,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z573,Z4203,Z573,Z573⟩,⟨Z1419,Z5230,Z1419,Z1419⟩,⟨(R u108 Z2178 108),Z6382,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u124 Z3079 124),Z7182,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3506,Z7514,(R u1 Z45 1)⟩,⟨Z954,Z4536,Z954,Z954⟩,⟨(R u93 Z1580 93),Z5587,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2364 109),Z6584,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R Z296 u72 72),Z3759,Z7692,(R Z296 u72 72)⟩,⟨Z1127,Z4968,Z1127,Z1127⟩,⟨(R Z1840 u44 44),Z5989,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2558 113),Z6794,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z498,Z4086,(R Z7839 u64 64),Z498⟩,⟨Z1307,Z5115,Z1307,Z1307⟩,⟨(R u103 Z2012 103),(R Z6166 u64 64),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R Z2835 u120 120),Z6988,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4250,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u84 Z1450 84),Z5261,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u108 Z2222 108),Z6428,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u124 (R u108 Z3098 108) 124),Z7248,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3582,Z7570,(R u1 Z99 1)⟩,⟨(R u84 Z1019 84),Z4602,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1650,Z5654,Z1650,Z1650⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6622,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u103 Z346 103),Z3823,(R Z7722 u64 64),(R u103 Z346 103)⟩,⟨Z1155,Z4995,Z1155,Z1155⟩,⟨(R u108 Z1859 108),Z6022,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2605 113),Z6833,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z522,Z4130,Z522,Z522⟩,⟨Z1355,Z5147,Z1355,Z1355⟩,⟨(R u56 Z2042 56),Z6218,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u113 Z2927 113),Z7085,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z767,Z4352,Z767,Z767⟩,⟨(R u29 Z1477 29),Z5306,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6464,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3246,Z7307,Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z139,Z3641,Z7635,Z139⟩,⟨(R u84 Z1035 84),Z4906,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1723,Z5719,Z1723,Z1723⟩,⟨(R u113 Z2509 113),(R Z6688 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z3873,Z7754,(R u16 (R u8 Z368 8) 16)⟩,⟨Z1193,Z5024,Z1193,Z1193⟩,⟨Z1943,Z6070,Z1943,Z1943⟩,⟨(R u113 Z2708 113),Z6857,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z551,Z4163,Z551,Z551⟩,⟨Z1386,Z5209,Z1386,Z1386⟩,⟨(R u109 Z2121 109),Z6276,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2997 u126 126),Z7116,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z4432,(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨(R u93 Z1497 93),Z5455,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2306 45),Z6502,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3337,Z7354,Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3359,Z7362,(R u1 Z5 1)⟩,⟨(R u16 Z793 16),Z4450,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 Z1502 29),Z5464,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2316 109),Z6520,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u84 Z177 84),Z3651,Z7641,(R u84 Z177 84)⟩,⟨(R u84 Z1040 84),Z4911,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1756,Z5742,Z1756,Z1756⟩,⟨(R u113 Z2514 113),(R Z6706 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3878,(R Z7765 u64 64),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1199,Z5046,Z1199,Z1199⟩,⟨Z1949,Z6084,Z1949,Z1949⟩,⟨Z2734,Z6869,Z2734,Z2734⟩⟩,⟨⟨Z560,Z4170,Z560,Z560⟩,⟨Z1402,Z5215,Z1402,Z1402⟩,⟨(R Z2157 u44 44),Z6352,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3018,Z7148,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3465,Z7492,(R u65 Z32 65)⟩,⟨(R u84 Z920 84),Z4516,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1553,Z5533,Z1553,Z1553⟩,⟨(R u45 Z2334 45),Z6556,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u8 Z263 8),Z3719,(R Z7677 u64 64),(R u8 Z263 8)⟩,⟨Z1107,Z4936,Z1107,Z1107⟩,⟨Z1818,Z5964,Z1818,Z1818⟩,⟨(R u49 Z2531 49),Z6758,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z475,Z4063,Z7808,Z475⟩,⟨(R u84 Z1238 84),Z5092,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1973,Z6136,Z1973,Z1973⟩,⟨(R u56 Z2791 56),Z6920,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z593,Z4211,Z593,Z593⟩,⟨(R (R Z1439 u20 20) u60 60),Z5240,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2189,Z6396,Z2189,Z2189⟩,⟨(R u124 (R u108 Z3084 108) 124),Z7227,(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3538,Z7541,(R u65 Z66 65)⟩,⟨(R u84 Z967 84),Z4556,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u93 Z1591 93),Z5599,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2386 45),(R Z6597 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u8 Z302 8),Z3765,Z7699,(R u8 Z302 8)⟩,⟨Z1136,Z4974,Z1136,Z1136⟩,⟨Z1847,Z5996,Z1847,Z1847⟩,⟨(R u49 Z2578 49),Z6813,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z504,Z4096,Z504,Z504⟩,⟨Z1321,Z5126,Z1321,Z1321⟩,⟨(R u103 Z2020 103),Z6184,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u56 Z2847 56),Z7012,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z671,Z4318,Z671,Z671⟩,⟨(R u124 Z1455 124),Z5270,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2231,Z6440,Z2231,Z2231⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z7257,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3594,Z7597,(R u1 Z104 1)⟩,⟨(R u84 Z1024 84),Z4655,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1657 u80 80),Z5674,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u108 Z2467 108),Z6660,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨(R u8 Z357 8),Z3843,(R Z7732 u64 64),(R u8 Z357 8)⟩,⟨Z1169,Z5005,Z1169,Z1169⟩,⟨Z1867,Z6034,Z1867,Z1867⟩,⟨(R u113 Z2616 113),Z6840,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z536,Z4139,Z536,Z536⟩,⟨Z1360,Z5156,Z1360,Z1360⟩,⟨(R u56 Z2047 56),(R Z6232 u64 64),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2946,Z7092,Z2946,Z2946⟩⟩,⟨⟨Z776,Z4378,Z776,Z776⟩,⟨(R u93 Z1486 93),Z5426,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u124 (R u108 Z2285 108) 124),Z6476,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨(R u124 Z3296 124),Z7320,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3417,Z7372,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4470,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1506 29),Z5493,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2320 109),(R Z6532 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R Z189 u72 72),Z3671,Z7648,(R Z189 u72 72)⟩,⟨(R u29 Z1050 29),Z4916,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1762,Z5774,Z1762,Z1762⟩,⟨(R u113 Z2518 113),Z6720,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z429,Z3882,(R Z7775 u64 64),Z429⟩,⟨(R u8 Z1204 8),Z5060,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1954,Z6092,Z1954,Z1954⟩,⟨(R u56 Z2750 56),Z6874,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z564,Z4187,Z564,Z564⟩,⟨Z1409,Z5222,Z1409,Z1409⟩,⟨(R u108 Z2166 108),Z6362,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u124 Z3030 124),(R Z7166 u64 64),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3495,Z7503,(R u1 Z37 1)⟩,⟨(R u84 Z924 84),Z4526,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u29 Z1557 29),Z5541,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2338 45),(R Z6566 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z283,Z3733,(R Z7681 u64 64),Z283⟩,⟨Z1116,Z4956,Z1116,Z1116⟩,⟨Z1824,Z5976,Z1824,Z1824⟩,⟨(R u113 Z2551 113),Z6768,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z486,Z4070,(R Z7814 u64 64),Z486⟩,⟨(R u29 Z1267 29),Z5097,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u103 Z2004 103),Z6148,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u103 Z2827 103),Z6971,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u108 Z601 108),Z4227,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u124 Z1443 124),Z5248,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R Z2212 u44 44),Z6408,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z3089 124),(R Z7237 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3566,(R Z7545 u64 64),(R u65 Z70 65)⟩,⟨(R u84 Z972 84),Z4571,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u93 Z1595 93),Z5607,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6608,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R Z326 u39 39),Z3774,Z7706,(R Z326 u39 39)⟩,⟨Z1143,Z4981,Z1143,Z1143⟩,⟨(R u108 Z1852 108),Z6008,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u49 Z2588 49),Z6824,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z508,Z4104,Z508,Z508⟩,⟨Z1330,Z5132,Z1330,Z1330⟩,⟨(R u103 Z2025 103),Z6196,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u56 Z2856 56),(R Z7030 u64 64),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R Z719 u80 80),Z4328,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5279,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u108 Z2270 108),Z6450,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7266,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3615,Z7608,(R u65 Z118 65)⟩,⟨(R u84 Z1028 84),Z4676,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5693,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2485 u80 80),(R Z6672 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3850,Z7739,(R u16 (R u8 Z361 8) 16)⟩,⟨Z1173,Z5012,Z1173,Z1173⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6054,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6846,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z543,Z4147,Z543,Z543⟩,⟨Z1370,Z5172,Z1370,Z1370⟩,⟨(R u103 Z2057 103),Z6252,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u62 Z2965 62),Z7107,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u16 Z781 16),Z4401,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1490 93),Z5436,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u108 Z2290 108),Z6484,(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨(R (R Z3314 u120 120) u126 126),Z7335,(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3451,Z7383,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4479,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5514,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2324 109),Z6537,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3677,Z7656,(R u65 Z227 65)⟩,⟨(R u93 Z1076 93),Z4924,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1788 u39 39),Z5802,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2522,(R Z6730 u64 64),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z446 65),Z3886,Z7789,(R u65 Z446 65)⟩,⟨(R u56 (R u8 Z1211 8) 56),Z5064,(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨Z1963,Z6108,Z1963,Z1963⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z6880 u64 64),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z568,Z4198,Z568,Z568⟩,⟨Z1413,Z5226,Z1413,Z1413⟩,⟨(R u108 Z2175 108),Z6370,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u124 Z3034 124),Z7178,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3501,Z7508,(R u1 Z42 1)⟩,⟨Z934,Z4532,Z934,Z934⟩,⟨(R u29 Z1567 29),Z5571,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2359 109),Z6578,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z293,Z3739,Z7688,Z293⟩,⟨Z1121,Z4965,Z1121,Z1121⟩,⟨Z1831,Z5984,Z1831,Z1831⟩,⟨(R u113 Z2555 113),Z6773,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z495,Z4079,Z7834,Z495⟩,⟨(R u93 Z1292 93),Z5108,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2009 103),Z6156,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2831,Z6979,Z2831,Z2831⟩⟩,⟨⟨(R Z612 u80 80),Z4234,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u84 Z1447 84),Z5257,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u108 Z2218 108),Z6418,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z7242,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3578,Z7567,(R u1 Z90 1)⟩,⟨(R u84 Z1016 84),Z4595,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1628 u64 64),Z5638,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u109 Z2420 109),Z6616,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z343,Z3799,(R Z7711 u64 64),Z343⟩,⟨Z1147,Z4991,Z1147,Z1147⟩,⟨Z1856,Z6016,Z1856,Z1856⟩,⟨(R u113 Z2602 113),Z6829,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z512,Z4122,Z512,Z512⟩,⟨Z1348,Z5141,Z1348,Z1348⟩,⟨(R u103 Z2029 103),Z6212,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R (R u56 Z2865 56) u64 64),Z7082,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z724,Z4347,Z724,Z724⟩,⟨(R u29 Z1473 29),Z5297,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u108 Z2275 108),Z6458,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7278,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3632,(R Z7626 u64 64),(R u65 Z128 65)⟩,⟨(R u84 Z1032 84),Z4707,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5712,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2506 113),Z6678,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u8 Z365 8),Z3861,Z7744,(R u8 Z365 8)⟩,⟨Z1183,Z5020,Z1183,Z1183⟩,⟨Z1936,Z6064,Z1936,Z1936⟩,⟨Z2681,Z6851,Z2681,Z2681⟩⟩,⟨⟨Z547,Z4154,Z547,Z547⟩,⟨Z1381,Z5182,Z1381,Z1381⟩,⟨(R u45 Z2084 45),Z6264,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2986 124),Z7112,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4426,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u93 Z1494 93),Z5448,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2302 45),(R Z6492 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3328,Z7344,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3458,(R Z7394 u64 64),(R u65 Z28 65)⟩,⟨Z901,Z4495,Z901,Z901⟩,⟨(R u93 Z1531 93),Z5523,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2329,Z6548,Z2329,Z2329⟩⟩,⟨⟨Z247,Z3712,Z7663,Z247⟩,⟨Z1091,Z4928,Z1091,Z1091⟩,⟨(R u103 Z1798 103),Z5954,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2526 49),Z6753,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z465,Z4054,Z7804,Z465⟩,⟨(R u56 (R u8 Z1221 8) 56),Z5072,(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨Z1968,Z6124,Z1968,Z1968⟩,⟨(R Z2785 u126 126),Z6889,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u16 Z576 16),Z4204,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1425,Z5234,Z1425,Z1425⟩,⟨Z2179,Z6384,Z2179,Z2179⟩,⟨(R u124 Z3080 124),Z7183,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3527,Z7516,(R u65 Z62 65)⟩,⟨(R Z957 u20 20),Z4550,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1581 93),Z5591,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2381 u126 126),Z6588,(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨(R Z297 u72 72),Z3760,Z7694,(R Z297 u72 72)⟩,⟨Z1132,Z4969,Z1132,Z1132⟩,⟨(R Z1842 u44 44),Z5990,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2574,Z6798,Z2574,Z2574⟩⟩,⟨⟨Z499,Z4087,Z7844,Z499⟩,⟨Z1309,Z5116,Z1309,Z1309⟩,⟨(R u103 Z2013 103),(R Z6168 u64 64),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u56 Z2841 56),(R Z6991 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4251,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1451,Z5262,Z1451,Z1451⟩,⟨(R u108 Z2223 108),Z6430,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u124 Z3100 124),Z7249,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3585,Z7572,(R u1 Z100 1)⟩,⟨(R u84 Z1020 84),Z4603,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1653 u80 80),Z5658,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u109 Z2424 109),Z6624,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R Z347 u72 72),Z3826,Z7724,(R Z347 u72 72)⟩,⟨Z1158,Z4997,Z1158,Z1158⟩,⟨Z1860,Z6024,Z1860,Z1860⟩,⟨(R u113 Z2612 113),Z6834,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z525,Z4132,Z525,Z525⟩,⟨Z1356,Z5148,Z1356,Z1356⟩,⟨(R u8 Z2043 8),Z6220,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u113 Z2933 113),Z7086,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z771 u80 80),Z4366,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1478 29),Z5418,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u108 Z2281 108),Z6470,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3258,Z7308,Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z141,Z3642,Z7637,Z141⟩,⟨(R u84 Z1036 84),Z4907,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1735,Z5720,Z1735,Z1735⟩,⟨(R u113 Z2510 113),Z6692,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u8 Z369 8),Z3874,Z7757,(R u8 Z369 8)⟩,⟨Z1195,Z5028,Z1195,Z1195⟩,⟨Z1945,Z6072,Z1945,Z1945⟩,⟨(R u113 Z2713 113),Z6858,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z555,Z4164,Z555,Z555⟩,⟨Z1390,Z5210,Z1390,Z1390⟩,⟨(R u109 Z2122 109),Z6280,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2999,(R Z7117 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u16 Z789 16),Z4435,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1498 93),Z5457,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6504,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3339,Z7356,Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3385,Z7364,(R u1 Z11 1)⟩,⟨(R u16 (R u8 Z794 8) 16),Z4451,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u29 Z1503 29),Z5468,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2317 109),Z6524,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u84 Z181 84),Z3652,(R Z7642 u64 64),(R u84 Z181 84)⟩,⟨(R u84 Z1041 84),Z4912,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1759,Z5746,Z1759,Z1759⟩,⟨(R u113 Z2515 113),(R Z6708 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u8 Z376 8),Z3879,Z7770,(R u8 Z376 8)⟩,⟨Z1200,Z5050,Z1200,Z1200⟩,⟨Z1950,Z6086,Z1950,Z1950⟩,⟨(R u62 (R u56 Z2745 56) 62),Z6871,(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z561,Z4171,Z561,Z561⟩,⟨Z1406,Z5216,Z1406,Z1406⟩,⟨(R Z2158 u44 44),Z6354,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z3023 u60 60),(R Z7151 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3488,Z7493,(R u65 Z34 65)⟩,⟨(R u84 Z921 84),Z4518,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 Z1554 29),Z5535,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6560,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z267,Z3721,Z7678,Z267⟩,⟨Z1108,Z4952,Z1108,Z1108⟩,⟨Z1819,Z5966,Z1819,Z1819⟩,⟨(R u49 Z2532 49),Z6759,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z476,Z4064,Z7809,Z476⟩,⟨(R (R Z1251 u72 72) u120 120),Z5093,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1974,Z6138,Z1974,Z1974⟩,⟨(R u56 Z2792 56),Z6947,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z594,Z4212,Z594,Z594⟩,⟨Z1440,Z5242,Z1440,Z1440⟩,⟨Z2209,(R Z6400 u64 64),Z2209,Z2209⟩,⟨(R u124 Z3085 124),Z7228,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3539,Z7542,(R u65 Z67 65)⟩,⟨(R u84 Z968 84),Z4563,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u93 Z1592 93),Z5601,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2394 45),(R Z6598 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u8 Z305 8),Z3767,Z7700,(R u8 Z305 8)⟩,⟨Z1137,Z4978,Z1137,Z1137⟩,⟨Z1848,Z5998,Z1848,Z1848⟩,⟨(R u49 Z2579 49),(R Z6817 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z505,Z4099,Z505,Z505⟩,⟨Z1322,Z5127,Z1322,Z1322⟩,⟨(R u103 Z2021 103),Z6186,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u56 Z2850 56),(R Z7015 u64 64),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u16 Z682 16),Z4322,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u84 Z1456 84),Z5271,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2235,Z6444,Z2235,Z2235⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z7259,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3596,(R Z7604 u64 64),(R u65 Z115 65)⟩,⟨(R u84 Z1025 84),Z4656,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1658 u80 80),Z5675,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u108 Z2472 108),Z6664,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3847,Z7733,(R u16 (R u8 Z358 8) 16)⟩,⟨Z1170,Z5006,Z1170,Z1170⟩,⟨Z1871,Z6046,Z1871,Z1871⟩,⟨(R u113 Z2617 113),Z6842,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z537,Z4143,Z537,Z537⟩,⟨Z1362,Z5158,Z1362,Z1362⟩,⟨(R u8 Z2048 8),Z6244,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u62 Z2952 62),Z7093,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u16 Z778 16),Z4380,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1487 93),Z5432,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u108 Z2286 108),Z6478,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u124 Z3297 124),Z7323,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3427,Z7373,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4471,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5494,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2321 109),Z6533,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3672,(R Z7651 u64 64),(R u1 Z195 1)⟩,⟨(R u29 Z1056 29),Z4920,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1763,Z5782,Z1763,Z1763⟩,⟨(R u113 Z2519 113),Z6723,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3883,Z7782,(R u65 Z434 65)⟩,⟨(R u56 Z1205 56),Z5061,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1957,Z6096,Z1957,Z1957⟩,⟨(R u62 Z2754 62),Z6875,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z565,Z4188,Z565,Z565⟩,⟨Z1410,Z5223,Z1410,Z1410⟩,⟨Z2170,Z6364,Z2170,Z2170⟩,⟨(R u124 Z3031 124),(R Z7169 u64 64),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3496,Z7504,(R u1 Z38 1)⟩,⟨(R u84 Z925 84),Z4527,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u29 Z1564 29),Z5546,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z6568 u64 64),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z290,Z3735,(R Z7684 u64 64),Z290⟩,⟨Z1117,Z4957,Z1117,Z1117⟩,⟨Z1825,Z5978,Z1825,Z1825⟩,⟨(R u113 Z2552 113),Z6769,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z488,Z4071,(R Z7816 u64 64),Z488⟩,⟨(R u93 Z1281 93),Z5102,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2006 103),Z6150,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2828,Z6974,Z2828,Z2828⟩⟩,⟨⟨(R u108 Z606 108),Z4228,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u84 Z1444 84),Z5249,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R Z2213 u44 44),Z6410,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u124 (R u108 Z3090 108) 124),Z7238,(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3572,Z7552,(R u65 Z71 65)⟩,⟨Z979,Z4572,Z979,Z979⟩,⟨Z1606,Z5618,Z1606,Z1606⟩,⟨(R u109 Z2411 109),Z6610,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z340,Z3793,Z7707,Z340⟩,⟨Z1144,Z4982,Z1144,Z1144⟩,⟨(R u108 Z1853 108),Z6010,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u49 Z2589 49),Z6825,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z509,Z4118,Z509,Z509⟩,⟨Z1333,Z5133,Z1333,Z1333⟩,⟨(R u103 Z2026 103),Z6200,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u56 Z2859 56),Z7039,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R Z720 u80 80),Z4332,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1468 29),Z5280,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6452,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3211,Z7267,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3617,(R Z7611 u64 64),(R u65 Z125 65)⟩,⟨(R u84 Z1029 84),Z4691,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5701,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2492 49),Z6673,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3854,(R Z7740 u64 64),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1175,Z5014,Z1175,Z1175⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6056,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u124 (R u84 Z2663 84) 124),(R Z6847 u64 64),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z544,Z4148,Z544,Z544⟩,⟨Z1374,Z5173,Z1374,Z1374⟩,⟨(R u103 Z2058 103),Z6256,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R Z2970 u60 60),Z7108,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4402,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u93 Z1491 93),Z5438,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2297 45),Z6488,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3318,Z7341,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3452,(R Z7387 u64 64),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4487,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1527 93),Z5516,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2325 109),Z6538,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3707,(R Z7659 u64 64),(R u65 Z232 65)⟩,⟨(R u93 Z1077 93),Z4925,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1789,Z5810,Z1789,Z1789⟩,⟨(R u49 Z2523 49),Z6743,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4050,(R Z7790 u64 64),(R u65 Z447 65)⟩,⟨(R u8 Z1215 8),Z5066,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1964,Z6118,Z1964,Z1964⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z6882 u64 64),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u16 Z570 16),Z4200,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1414,Z5228,Z1414,Z1414⟩,⟨(R u108 Z2176 108),Z6372,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u124 Z3035 124),Z7179,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3503,(R Z7511 u64 64),(R u1 Z43 1)⟩,⟨Z936,Z4534,Z936,Z936⟩,⟨(R u29 Z1568 29),Z5572,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2360 109),Z6580,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z294 u72 72),Z3756,Z7689,(R Z294 u72 72)⟩,⟨Z1122,Z4966,Z1122,Z1122⟩,⟨Z1834,Z5986,Z1834,Z1834⟩,⟨(R u113 Z2556 113),Z6774,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z496,Z4080,Z7835,Z496⟩,⟨(R u93 Z1293 93),Z5109,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2010 103),Z6160,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u103 Z2832 103),(R Z6981 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4235,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5258,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u108 Z2219 108),Z6420,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u124 (R u108 Z3095 108) 124),Z7243,(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3579,Z7568,(R u1 Z91 1)⟩,⟨(R u84 Z1017 84),Z4599,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1641,Z5646,Z1641,Z1641⟩,⟨(R u109 Z2421 109),Z6618,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u103 Z344 103),Z3800,Z7718,(R u103 Z344 103)⟩,⟨Z1148,Z4992,Z1148,Z1148⟩,⟨Z1857,Z6018,Z1857,Z1857⟩,⟨(R u113 Z2603 113),Z6830,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z518,Z4123,Z518,Z518⟩,⟨Z1353,Z5142,Z1353,Z1353⟩,⟨Z2030,Z6214,Z2030,Z2030⟩,⟨(R (R u56 Z2866 56) u64 64),Z7083,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u16 Z729 16),Z4350,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1474 29),Z5298,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6460,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨(R Z3237 u61 61),Z7284,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3633,(R Z7629 u64 64),(R u65 Z129 65)⟩,⟨(R u84 Z1033 84),Z4708,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5716,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2507 113),Z6680,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u8 Z366 8),Z3866,Z7746,(R u8 Z366 8)⟩,⟨Z1184,Z5022,Z1184,Z1184⟩,⟨Z1937,Z6066,Z1937,Z1937⟩,⟨(R u49 Z2682 49),Z6854,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z548,Z4155,Z548,Z548⟩,⟨Z1382,Z5186,Z1382,Z1382⟩,⟨(R u109 Z2110 109),Z6272,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2987 124),Z7113,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4427,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u93 Z1495 93),Z5449,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2303 45),Z6496,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3333,Z7345,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3460,(R Z7397 u64 64),(R u65 Z29 65)⟩,⟨(R Z905 u20 20),Z4496,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1532 93),Z5526,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2330 45),Z6550,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u8 Z250 8),Z3715,(R Z7666 u64 64),(R u8 Z250 8)⟩,⟨Z1095,Z4930,Z1095,Z1095⟩,⟨(R u103 Z1808 103),Z5958,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2528 49),Z6754,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z469,Z4055,Z7805,Z469⟩,⟨(R u84 Z1228 84),Z5088,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1969,Z6128,Z1969,Z1969⟩,⟨(R (R Z2786 u120 120) u126 126),Z6893,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u16 Z577 16),Z4206,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R (R Z1435 u20 20) u60 60),Z5235,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨Z2180,Z6386,Z2180,Z2180⟩,⟨(R u124 (R u108 Z3081 108) 124),(R Z7187 u64 64),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3528,Z7523,(R u65 Z63 65)⟩,⟨(R Z958 u20 20),Z4551,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u93 Z1582 93),Z5592,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2382,Z6592,Z2382,Z2382⟩⟩,⟨⟨Z298,Z3761,Z7695,Z298⟩,⟨Z1133,Z4970,Z1133,Z1133⟩,⟨(R Z1844 u44 44),Z5992,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2575,Z6801,Z2575,Z2575⟩⟩,⟨⟨Z501,Z4088,(R Z7845 u64 64),Z501⟩,⟨Z1310,Z5117,Z1310,Z1310⟩,⟨(R u103 Z2015 103),Z6170,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u56 Z2843 56),Z6999,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4252,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u124 Z1452 124),Z5263,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u108 Z2224 108),Z6432,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7251,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3586,Z7574,(R u1 Z101 1)⟩,⟨(R u84 Z1021 84),Z4604,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1654,Z5666,Z1654,Z1654⟩,⟨Z2435,(R Z6628 u64 64),Z2435,Z2435⟩⟩,⟨⟨(R u8 Z354 8),Z3827,Z7725,(R u8 Z354 8)⟩,⟨Z1160,Z5001,Z1160,Z1160⟩,⟨(R u108 Z1861 108),(R Z6026 u64 64),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2613 113),Z6836,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z530,Z4134,Z530,Z530⟩,⟨Z1357,Z5150,Z1357,Z1357⟩,⟨(R u56 Z2044 56),Z6224,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u113 Z2934 113),Z7087,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z772 u80 80),Z4367,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5420,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6472,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨Z3260,Z7311,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3644,Z7638,(R u8 Z159 8)⟩,⟨(R u84 Z1037 84),Z4908,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1736,Z5724,Z1736,Z1736⟩,⟨(R u113 Z2511 113),Z6696,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3875,(R Z7758 u64 64),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1196,Z5037,Z1196,Z1196⟩,⟨Z1946,Z6078,Z1946,Z1946⟩,⟨(R u113 Z2714 113),Z6860,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z556,Z4167,Z556,Z556⟩,⟨Z1393,Z5211,Z1393,Z1393⟩,⟨Z2133,Z6284,Z2133,Z2133⟩,⟨Z3011,(R Z7127 u64 64),Z3011,Z3011⟩⟩,⟨⟨(R u16 Z790 16),Z4443,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1499 93),Z5458,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2313 109),Z6512,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3351,Z7357,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3395,(R Z7369 u64 64),(R u1 Z18 1)⟩,⟨(R u16 (R u8 Z795 8) 16),Z4452,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5476,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2318 109),Z6528,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u84 Z183 84),Z3654,Z7644,(R u84 Z183 84)⟩,⟨Z1042,Z4914,Z1042,Z1042⟩,⟨Z1760,Z5756,Z1760,Z1760⟩,⟨(R u113 Z2516 113),(R Z6712 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z406,Z3880,Z7771,Z406⟩,⟨Z1201,Z5058,Z1201,Z1201⟩,⟨Z1951,Z6088,Z1951,Z1951⟩,⟨(R u62 (R u56 Z2748 56) 62),Z6872,(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨Z562,Z4172,Z562,Z562⟩,⟨Z1407,Z5217,Z1407,Z1407⟩,⟨(R Z2159 u44 44),Z6356,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 Z3026 124),Z7158,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨Z35,Z3489,Z7501,Z35⟩,⟨(R u84 Z922 84),Z4519,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 Z1555 29),Z5536,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2336 45),Z6561,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z281,Z3722,Z7679,Z281⟩,⟨Z1111,Z4954,Z1111,Z1111⟩,⟨Z1821,Z5968,Z1821,Z1821⟩,⟨(R u113 Z2549 113),(R Z6763 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z478,Z4066,Z7810,Z478⟩,⟨Z1254,Z5095,Z1254,Z1254⟩,⟨Z1975,Z6140,Z1975,Z1975⟩,⟨(R u56 Z2794 56),Z6951,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R u108 Z595 108),Z4219,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u84 Z1441 84),Z5246,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R Z2210 u44 44),Z6402,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z7233,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3540,Z7543,(R u65 Z68 65)⟩,⟨(R u84 Z970 84),Z4567,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u93 Z1593 93),Z5602,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2395 45),(R Z6600 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u8 Z306 8),Z3771,Z7702,(R u8 Z306 8)⟩,⟨Z1140,Z4979,Z1140,Z1140⟩,⟨(R u108 Z1849 108),Z6000,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u49 Z2586 49),Z6819,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z506,Z4102,Z506,Z506⟩,⟨Z1323,Z5128,Z1323,Z1323⟩,⟨(R u103 Z2022 103),Z6188,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u56 Z2852 56),Z7027,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z696,Z4326,Z696,Z696⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5272,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨Z2241,(R Z6448 u64 64),Z2241,Z2241⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z7260,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3613,Z7606,(R u65 Z116 65)⟩,⟨(R u84 Z1026 84),Z4671,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5679,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u108 Z2473 108),Z6668,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R u8 Z359 8),Z3848,Z7735,(R u8 Z359 8)⟩,⟨Z1171,Z5007,Z1171,Z1171⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6050,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2626,Z6843,Z2626,Z2626⟩⟩,⟨⟨Z539,Z4144,Z539,Z539⟩,⟨Z1368,Z5159,Z1368,Z1368⟩,⟨(R u56 (R u8 Z2049 8) 56),Z6246,(R u56 (R u8 Z2049 8) 56),(R u56 (R u8 Z2049 8) 56)⟩,⟨(R u62 Z2953 62),(R Z7094 u64 64),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4384,(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u93 Z1488 93),Z5433,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u124 (R u108 Z2287 108) 124),Z6480,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨Z3300,Z7332,Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3428,Z7375,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4472,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1508 29),Z5502,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2322 109),Z6534,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3674,Z7652,(R u65 Z221 65)⟩,⟨(R u29 Z1057 29),Z4922,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1765,Z5797,Z1765,Z1765⟩,⟨(R u113 Z2520 113),Z6725,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3884,Z7785,(R u65 Z440 65)⟩,⟨(R u8 Z1209 8),Z5062,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1961,(R Z6098 u64 64),Z1961,Z1961⟩,⟨Z2770,Z6876,Z2770,Z2770⟩⟩,⟨⟨(R u16 Z566 16),Z4194,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1411,Z5224,Z1411,Z1411⟩,⟨Z2171,Z6366,Z2171,Z2171⟩,⟨(R u124 Z3032 124),Z7176,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3498,Z7506,(R u1 Z39 1)⟩,⟨Z926,Z4528,Z926,Z926⟩,⟨(R u29 Z1565 29),Z5554,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2356 109),Z6570,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z291,Z3737,(R Z7686 u64 64),Z291⟩,⟨Z1118,Z4960,Z1118,Z1118⟩,⟨Z1828,Z5980,Z1828,Z1828⟩,⟨(R u113 Z2553 113),Z6770,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z491,Z4075,(R Z7817 u64 64),Z491⟩,⟨(R u93 Z1286 93),Z5104,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2007 103),Z6152,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u103 Z2829 103),Z6977,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u108 Z607 108),Z4231,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1445,Z5251,Z1445,Z1445⟩,⟨Z2215,Z6412,Z2215,Z2215⟩,⟨(R u124 Z3091 124),Z7239,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨Z88,Z3574,Z7559,Z88⟩,⟨Z980,Z4587,Z980,Z980⟩,⟨(R u16 Z1618 16),Z5620,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u109 Z2412 109),Z6612,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u103 Z341 103),Z3794,Z7708,(R u103 Z341 103)⟩,⟨Z1145,Z4986,Z1145,Z1145⟩,⟨Z1854,Z6012,Z1854,Z1854⟩,⟨(R u49 Z2590 49),Z6826,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z510,Z4119,Z510,Z510⟩,⟨Z1336,Z5138,Z1336,Z1336⟩,⟨(R u103 Z2027 103),Z6202,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R (R u56 Z2862 56) u64 64),Z7054,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R Z721 u80 80),Z4334,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1470 29),Z5284,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u108 Z2272 108),Z6454,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7269,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3619,Z7618,(R u65 Z126 65)⟩,⟨(R u84 Z1030 84),Z4692,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5708,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2496 49),Z6674,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u8 Z363 8),Z3855,Z7742,(R u8 Z363 8)⟩,⟨Z1180,Z5015,Z1180,Z1180⟩,⟨Z1924,Z6060,Z1924,Z1924⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6848,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z545,Z4151,Z545,Z545⟩,⟨Z1375,Z5177,Z1375,Z1375⟩,⟨(R u103 Z2061 103),Z6260,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u124 Z2975 124),Z7109,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u16 Z783 16),Z4404,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1492 93),Z5443,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2299 45),(R Z6489 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3325,(R Z7342 u64 64),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3455,Z7390,(R u65 Z26 65)⟩,⟨Z883,Z4492,Z883,Z883⟩,⟨(R u93 Z1528 93),Z5521,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2326 109),Z6540,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3708,Z7661,(R u65 Z233 65)⟩,⟨(R u93 Z1082 93),Z4926,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1791 u39 39),Z5846,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2524 49),(R Z6747 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z455,Z4051,(R Z7793 u64 64),Z455⟩,⟨(R u56 Z1216 56),Z5067,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1966,Z6120,Z1966,Z1966⟩,⟨(R Z2783 u120 120),(R Z6883 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u16 Z571 16),Z4202,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1416,Z5229,Z1416,Z1416⟩,⟨(R u108 Z2177 108),Z6380,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3051,Z7180,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3505,Z7513,(R u1 Z44 1)⟩,⟨Z953,Z4535,Z953,Z953⟩,⟨(R u29 Z1569 29),Z5580,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2362 109),Z6582,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R Z295 u72 72),Z3758,Z7691,(R Z295 u72 72)⟩,⟨Z1124,Z4967,Z1124,Z1124⟩,⟨Z1837,Z5988,Z1837,Z1837⟩,⟨(R u113 Z2557 113),(R Z6778 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z497,Z4084,(R Z7836 u64 64),Z497⟩,⟨Z1304,Z5110,Z1304,Z1304⟩,⟨(R u103 Z2011 103),Z6164,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u103 Z2833 103),Z6984,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4236,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u124 Z1449 124),Z5259,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u108 Z2220 108),Z6426,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u124 (R u108 Z3097 108) 124),(R Z7247 u64 64),(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3581,Z7569,(R u1 Z92 1)⟩,⟨(R u84 Z1018 84),Z4600,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1647,Z5653,Z1647,Z1647⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6620,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R u103 Z345 103),Z3806,Z7719,(R u103 Z345 103)⟩,⟨Z1154,Z4993,Z1154,Z1154⟩,⟨(R u108 Z1858 108),Z6020,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2604 113),Z6831,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z519,Z4124,Z519,Z519⟩,⟨Z1354,Z5143,Z1354,Z1354⟩,⟨Z2041,Z6216,Z2041,Z2041⟩,⟨(R u49 Z2895 49),Z7084,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z750,Z4351,Z750,Z750⟩,⟨(R u29 Z1475 29),Z5302,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u124 (R u108 Z2278 108) 124),Z6462,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨Z3245,Z7285,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3639,Z7634,(R u65 Z130 65)⟩,⟨(R u84 Z1034 84),Z4904,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1712,Z5718,Z1712,Z1712⟩,⟨(R u113 Z2508 113),Z6682,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z3868,(R Z7747 u64 64),(R u16 (R u8 Z367 8) 16)⟩,⟨Z1190,Z5023,Z1190,Z1190⟩,⟨Z1940,Z6068,Z1940,Z1940⟩,⟨(R Z2705 u61 61),(R Z6855 u64 64),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z550,Z4156,Z550,Z550⟩,⟨Z1383,Z5208,Z1383,Z1383⟩,⟨(R u109 Z2116 109),Z6274,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2988 124),Z7114,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u16 Z787 16),Z4428,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1496 93),Z5454,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2305 45),Z6500,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3335,(R Z7352 u64 64),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3462,Z7489,(R u65 Z30 65)⟩,⟨(R Z906 u20 20),Z4511,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1534 93),Z5527,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2331 45),Z6552,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u8 Z261 8),Z3716,Z7673,(R u8 Z261 8)⟩,⟨Z1098,Z4931,Z1098,Z1098⟩,⟨(R u103 Z1809 103),Z5960,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2529 49),Z6755,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z471,Z4056,Z7806,Z471⟩,⟨Z1229,Z5089,Z1229,Z1229⟩,⟨Z1971,Z6130,Z1971,Z1971⟩,⟨Z2787,Z6896,Z2787,Z2787⟩⟩,⟨⟨Z579,Z4207,Z579,Z579⟩,⟨(R (R Z1437 u20 20) u60 60),Z5236,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2182,Z6388,Z2182,Z2182⟩,⟨(R u124 Z3082 124),Z7203,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3531,Z7531,(R u65 Z64 65)⟩,⟨(R Z959 u20 20),Z4552,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1583 93),Z5593,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2383 45),Z6593,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z299 u72 72),Z3762,(R Z7696 u64 64),(R Z299 u72 72)⟩,⟨Z1134,Z4972,Z1134,Z1134⟩,⟨Z1845,Z5993,Z1845,Z1845⟩,⟨(R u49 Z2576 49),(R Z6805 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z502,Z4094,Z7846,Z502⟩,⟨Z1311,Z5118,Z1311,Z1311⟩,⟨(R u103 Z2016 103),Z6172,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u56 Z2844 56),Z7001,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4314,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u84 Z1453 84),Z5267,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u108 Z2225 108),Z6434,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7252,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3589,Z7576,(R u1 Z102 1)⟩,⟨(R u84 Z1022 84),Z4619,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1655 u80 80),Z5667,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6654,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3829,(R Z7726 u64 64),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1161,Z5002,Z1161,Z1161⟩,⟨(R u108 Z1862 108),(R Z6028 u64 64),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u113 Z2614 113),(R Z6838 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z531,Z4136,Z531,Z531⟩,⟨Z1358,Z5151,Z1358,Z1358⟩,⟨(R u8 Z2045 8),Z6228,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u113 Z2939 113),Z7089,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z773 u80 80),Z4374,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1484 93),Z5422,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u108 Z2283 108),Z6473,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3261,Z7312,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3647,Z7639,(R Z165 u20 20)⟩,⟨(R u84 Z1038 84),Z4909,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1737,Z5733,Z1737,Z1737⟩,⟨(R u113 Z2512 113),(R Z6700 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3876,Z7761,(R u16 (R u8 Z371 8) 16)⟩,⟨Z1197,Z5041,Z1197,Z1197⟩,⟨Z1947,Z6080,Z1947,Z1947⟩,⟨(R u113 Z2720 113),Z6861,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z557,Z4168,Z557,Z557⟩,⟨Z1394,Z5212,Z1394,Z1394⟩,⟨Z2136,Z6288,Z2136,Z2136⟩,⟨Z3012,Z7132,Z3012,Z3012⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z4444,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨Z1500,Z5459,Z1500,Z1500⟩,⟨(R u109 Z2314 109),Z6514,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3352,Z7358,Z3352,Z3352⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36529 ok36529)
