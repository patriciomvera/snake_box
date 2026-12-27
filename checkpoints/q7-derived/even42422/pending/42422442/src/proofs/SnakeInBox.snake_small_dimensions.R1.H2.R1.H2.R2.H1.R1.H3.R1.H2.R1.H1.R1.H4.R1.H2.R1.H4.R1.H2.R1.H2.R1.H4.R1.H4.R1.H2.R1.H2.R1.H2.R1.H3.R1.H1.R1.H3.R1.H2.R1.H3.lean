import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s18531 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139649654702126) (lf 57349) (lf 57349)) (node (lf 127005875364007) (lf 1130538757541249062) (lf 127005875364007) (lf 127005875364007)) (lf 1761367) (lf 3408183)) (node (node (lf 900803497552822404) (lf 7822284277342989189172) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 106114751766673) (lf 8707493781512778776584) (lf 106114751766673) (lf 106114751766673)) (lf 7852564517) (lf 83572547584016)) (node (node (lf 117108257235091) (lf 1130494775062216712) (lf 117108257235091) (lf 117108257235091)) (node (lf 1548443) (lf 9445408587055846572052) (lf 1548443) (lf 1548443)) (lf 70926084202545) (lf 7084252369413516525592)) (node (node (lf 101165338624136) (lf 747682760227078164) (lf 101165338624136) (lf 101165338624136)) (node (lf 7047028805) (lf 9445525690541763067942) (lf 7047028805) (lf 7047028805)) (lf 115457138711704186634616894) (lf 7527136358968959959068))) (node (node (node (lf 4630585349) (lf 117661166649416) (lf 4630585349) (lf 4630585349)) (node (lf 33538393350157) (lf 882806692436803640) (lf 33538393350157) (lf 33538393350157)) (lf 1549285556453179416) (lf 3293509)) (node (node (lf 95117487743115) (lf 109963377180726) (lf 95117487743115) (lf 95117487743115)) (node (lf 31339638464533) (lf 6494001586253917896712) (lf 31339638464533) (lf 31339638464533)) (lf 7047274535) (lf 6715326490739862650896)) (node (node (lf 30238650327059) (lf 1130538755527983112) (lf 30238650327059) (lf 30238650327059)) (node (lf 4094009373) (lf 9076861015148939018260) (lf 4094009373) (lf 4094009373)) (lf 16577880275) (lf 123155503644696)) (node (node (lf 990895282651873420) (lf 738675561106538518) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 59928551661581) (lf 9445561724836340236336) (lf 59928551661581) (lf 59928551661581)) (lf 17248952513) (lf 9371909845535072895004))) (node (node (node (lf 13221798021) (lf 98967589650476) (lf 13221798021) (lf 13221798021)) (node (lf 8707709976289488437388) (lf 138001863524420) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 15101305045) (lf 3260777)) (node (node (lf 25840603766799) (lf 9371909865326282195008) (lf 25840603766799) (lf 25840603766799)) (node (lf 31339772698647) (lf 9003074032256896827400) (lf 31339772698647) (lf 31339772698647)) (lf 1621357445551784008) (lf 6420241635954756255760)) (node (node (lf 118208171532423) (lf 1130511268005314572) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953575599) (lf 9076861016248450646038) (lf 12953575599) (lf 12953575599)) (lf 13798732086116386390070) (lf 7822131141761518780444)) (node (node (lf 6509813785) (lf 1153006726825377814) (lf 6509813785) (lf 6509813785)) (node (lf 1974497) (lf 9445615772429915291704) (lf 1974497) (lf 1974497)) (lf 3227913) (lf 100066161770526))) (node (node (node (lf 40133852209159) (lf 8855247898978539700270) (lf 40133852209159) (lf 40133852209159)) (node (lf 62125695688749) (lf 1108015258624950299) (lf 62125695688749) (lf 62125695688749)) (lf 942183) (lf 3211639)) (node (node (lf 97316510998665) (lf 131955757547606) (lf 97316510998665) (lf 97316510998665)) (node (lf 35737953558581) (lf 8560172032700990390284) (lf 35737953558581) (lf 35737953558581)) (lf 1067481769849749676) (lf 7822284257551779889168)) (node (node (lf 31337759285257) (lf 96767425511438) (lf 31337759285257) (lf 31337759285257)) (node (lf 1613893) (lf 9445561718239270469668) (lf 1613893) (lf 1613893)) (lf 17248985273) (lf 7084324429206577840156)) (node (node (lf 1315106070263595045) (lf 1130537657895387172) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 5704933445) (lf 1062977062791118952) (lf 5704933445) (lf 5704933445)) (lf 3227941) (lf 139648580960286)))) (node (node (node (node (lf 155655) (lf 123157382692916) (lf 155655) (lf 155655)) (node (lf 1035927981531652230) (lf 882802294390292528) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 16577650839) (lf 3277113)) (node (node (lf 1006739467) (lf 7822338320538517733428) (lf 1006739467) (lf 1006739467)) (node (lf 1080969475564880016) (lf 1152996279987585032) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 15638241477) (lf 5829873768000938803216)) (node (node (lf 99516071190661) (lf 1130504670667014152) (lf 99516071190661) (lf 99516071190661)) (node (lf 1564827) (lf 7231871355800711905300) (lf 1564827) (lf 1564827)) (lf 70926084153393) (lf 86871619387416)) (node (node (lf 1286299) (lf 1130504671472320532) (lf 1286299) (lf 1286299)) (node (lf 1646789) (lf 882796793812254758) (lf 1646789) (lf 1646789)) (lf 1153061709118619838) (lf 9371810766343270563868))) (node (node (node (lf 2483200005) (lf 139651399532616) (lf 2483200005) (lf 2483200005)) (node (lf 97318390292621) (lf 1062950677531951160) (lf 97318390292621) (lf 97318390292621)) (lf 778315) (lf 3424599)) (node (node (lf 95117487743109) (lf 7822320312737077985344) (lf 95117487743109) (lf 95117487743109)) (node (lf 101716973625493) (lf 8707655911099364409352) (lf 101716973625493) (lf 101716973625493)) (lf 16577798375) (lf 86871082516496)) (node (node (lf 84023517546404981246148614) (lf 698139315498287116) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12685058221) (lf 7231916392896497319958) (lf 12685058221) (lf 12685058221)) (lf 13724904574675183108148) (lf 98966247473176)) (node (node (lf 6375596047) (lf 1130500273559961622) (lf 6375596047) (lf 6375596047)) (node (lf 13758931085) (lf 9076680886557006659632) (lf 13758931085) (lf 13758931085)) (lf 3187075) (lf 94568603549726))) (node (node (node (lf 1543577607) (lf 7896071249239915102252) (lf 1543577607) (lf 1543577607)) (node (lf 61026184060943) (lf 1062977065811017832) (lf 61026184060943) (lf 61026184060943)) (lf 14832738461) (lf 3162479)) (node (node (lf 9961448981879765196806) (lf 139650862661696) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 93696104730989123407855638) (lf 1152996279988371464) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1080992019110461640) (lf 8855211853688846254096)) (node (node (lf 1253401) (lf 1130533258238197772) (lf 1253401) (lf 1253401)) (node (lf 12819292319) (lf 6494001601647080685604) (lf 12819292319) (lf 12819292319)) (lf 17114783975) (lf 9371657643955939688476)) (node (node (lf 1946361873) (lf 792723704772952100) (lf 1946361873) (lf 1946361873)) (node (lf 16174915785) (lf 1153022668267438136) (lf 16174915785) (lf 16174915785)) (lf 3178765) (lf 7822284265248361283614))) (node (node (node (lf 9740205143286557491204) (lf 7379562416274619760686) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 35737416605713) (lf 1153059509154873452) (lf 35737416605713) (lf 35737416605713)) (lf 1925349) (lf 3449251)) (node (node (lf 96766755176584) (lf 129752774959212) (lf 96766755176584) (lf 96766755176584)) (node (lf 101717107974297) (lf 9076861010750892507148) (lf 101717107974297) (lf 101717107974297)) (lf 69826438324271) (lf 7527172381168909221904)) (node (node (lf 204809) (lf 127553751547918) (lf 204809) (lf 204809)) (node (lf 11953940565910847266820) (lf 9445615761434799013924) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 1153056760913526968) (lf 7895981168451274506268)) (node (node (lf 99517413499013) (lf 1130500274633703462) (lf 99517413499013) (lf 99517413499013)) (node (lf 64327135043605) (lf 9445840978799563292776) (lf 64327135043605) (lf 64327135043605)) (lf 3162407) (lf 109962706092076)))) (node (node (node (node (lf 1204357) (lf 117659958689846) (lf 1204357) (lf 1204357)) (node (lf 15772000427) (lf 1062946279485440048) (lf 15772000427) (lf 15772000427)) (lf 6510272585) (lf 3522875)) (node (node (lf 42334217674763) (lf 9371900851529957670964) (lf 42334217674763) (lf 42334217674763)) (node (lf 12282405043) (lf 6789077433839769534472) (lf 12282405043) (lf 12282405043)) (lf 15906676901) (lf 7526974222785304559632)) (node (node (lf 117110136348821) (lf 1130531058946473992) (lf 117110136348821) (lf 117110136348821)) (node (lf 2056371) (lf 7231952420594004721684) (lf 2056371) (lf 2056371)) (lf 17248952557) (lf 8264852997332330070040)) (node (node (lf 1286173) (lf 1130531059751780372) (lf 1286173) (lf 1286173)) (node (lf 1646729) (lf 9003074048749571244070) (lf 1646729) (lf 1646729)) (lf 70927023743041) (lf 9371846795140289593372))) (node (node (node (lf 10000343173) (lf 1835104) (lf 10000343173) (lf 10000343173)) (node (lf 103915728511117) (lf 1130538758749208632) (lf 103915728511117) (lf 103915728511117)) (lf 2056413) (lf 3539291)) (node (node (lf 95118293049477) (lf 112163071557696) (lf 95118293049477) (lf 95118293049477)) (node (lf 6936804533563976614036) (lf 8707691939896383438856) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 16577781927) (lf 98965710602256)) (node (node (lf 118207768879251) (lf 1130493675819008012) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362592303) (lf 8707691947592964833302) (lf 4362592303) (lf 4362592303)) (lf 16443547861) (lf 105563317338136)) (node (node (lf 104464276209814) (lf 1044920335768289302) (lf 104464276209814) (lf 104464276209814)) (node (lf 1062970472097415308) (lf 9003056039848619868208) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 3260675) (lf 1294366))) (node (node (node (lf 2617434119) (lf 7822320301741961707564) (lf 2617434119) (lf 2617434119)) (node (lf 855780697969082534) (lf 1130537662458789992) (lf 855780697969082534) (lf 855780697969082534)) (lf 8523603999) (lf 3375473)) (node (node (lf 26939175854093) (lf 131954818023496) (lf 26939175854093) (lf 26939175854093)) (node (lf 135801968320663) (lf 8559955859918876213260) (lf 135801968320663) (lf 135801968320663)) (lf 62129722466349) (lf 8855220860888101011472)) (node (node (lf 1677910037) (lf 1130538755796418572) (lf 1677910037) (lf 1677910037)) (node (lf 4362543153) (lf 6789194542823244169252) (lf 4362543153) (lf 4362543153)) (lf 16577650871) (lf 100066027552796)) (node (node (lf 6509797393) (lf 882795697320525860) (lf 6509797393) (lf 6509797393)) (node (lf 16175079569) (lf 9445777908613570691140) (lf 16175079569) (lf 16175079569)) (lf 3244303) (lf 9371810767442782191646))) (node (node (node (lf 110511187370119) (lf 8855301942174068244526) (lf 110511187370119) (lf 110511187370119)) (node (lf 11215908654132681342992) (lf 138005219033198) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 7315726437) (lf 3359103)) (node (node (lf 10134659219) (lf 137997836206088) (lf 10134659219) (lf 10134659219)) (node (lf 106115288703129) (lf 1062946276330831886) (lf 106115288703129) (lf 106115288703129)) (lf 13503584177088541540398) (lf 112159850332176)) (node (node (lf 101715094462613) (lf 16845225998) (lf 101715094462613) (lf 101715094462613)) (node (lf 1026932878649892996) (lf 1062939679395774500) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 140753864818872) (lf 7822203199355556839452)) (node (node (lf 1026919682631049348) (lf 1044926383417786406) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 121510330671253) (lf 9445840980998586548332) (lf 121510330671253) (lf 121510330671253)) (lf 3309863) (lf 131952938975276)))) (node (node (node (node (lf 1089541) (lf 123158187999296) (lf 1089541) (lf 1089541)) (node (lf 26941055131661) (lf 1130537658700693552) (lf 26941055131661) (lf 26941055131661)) (lf 6510256153) (lf 3547567)) (node (node (lf 80999653353768227677749252) (lf 7822284278442500816950) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1482805) (lf 7231862342004387381256) (lf 1482805) (lf 1482805)) (lf 9003074085041038983332) (lf 9371648630159615164432)) (node (node (lf 7822230220957683957892) (lf 137997836992520) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9224227824150015983770) (lf 9076680871163843870740) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 17248952497) (lf 105563317338136)) (node (node (lf 121506572181645) (lf 137998642298900) (lf 121506572181645) (lf 121506572181645)) (node (lf 128106595131529) (lf 7231952435987167510576) (lf 128106595131529) (lf 128106595131529)) (lf 17249067201) (lf 116558702215196))) (node (node (node (lf 11074117765) (lf 7822203208151649861676) (lf 11074117765) (lf 11074117765)) (node (lf 8707709976289488486564) (lf 1130531062973005892) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 137453719142554) (lf 3195235)) (node (node (lf 7527046280383705464964) (lf 116561118134336) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9002857884217955877012) (lf 9002893888271801679880) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1621357445551800420) (lf 123154966773776)) (node (node (lf 100615582834823) (lf 1130500272888872972) (lf 100615582834823) (lf 100615582834823)) (node (lf 4228243487) (lf 8707908120375079010326) (lf 4228243487) (lf 4228243487)) (lf 2023543) (lf 86871887822876)) (node (node (lf 4362330141) (lf 137998776516630) (lf 4362330141) (lf 4362330141)) (node (lf 1679505) (lf 9445831940813982957616) (lf 1679505) (lf 1679505)) (lf 3482023) (lf 95668115193886))) (node (node (node (lf 11208417415) (lf 117659287601196) (lf 11208417415) (lf 11208417415)) (node (lf 104465350082726) (lf 129752774852716) (lf 104465350082726) (lf 104465350082726)) (lf 843877) (lf 3178869)) (node (node (lf 1140957193) (lf 139651667968076) (lf 1140957193) (lf 1140957193)) (node (lf 9076626847213796245654) (lf 8560081960708442816524) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 132507057823917) (lf 98965710602256)) (node (node (lf 1677910025) (lf 90170355646478) (lf 1677910025) (lf 1677910025)) (node (lf 9445602264933595545776) (lf 792723701753053220) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 17249001705) (lf 123155772080156)) (node (node (lf 6510092313) (lf 1062939682415673380) (lf 6510092313) (lf 6510092313)) (node (lf 14295916691) (lf 1098986069003452484) (lf 14295916691) (lf 14295916691)) (lf 3391773) (lf 116558836432926))) (node (node (node (lf 110511187435657) (lf 117659421818926) (lf 110511187435657) (lf 110511187435657)) (node (lf 106114751783085) (lf 1153059509691744372) (lf 106114751783085) (lf 106114751783085)) (lf 7852630117) (lf 3473791)) (node (node (lf 83418980732527781374738436) (lf 1130485978969063432) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 94905178124558540946620442) (lf 1153029265336860686) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 70926084202605) (lf 131951059927056)) (node (node (lf 84122707067016) (lf 698140415546802196) (lf 84122707067016) (lf 84122707067016)) (node (lf 1892567) (lf 7231916401692590342182) (lf 1892567) (lf 1892567)) (lf 2056427) (lf 7379517370382741323804)) (node (node (lf 1324114368627269638) (lf 91269867880486) (lf 1324114368627269638) (lf 1324114368627269638)) (lf 1098999269653364884) (lf 3457325) (lf 109962840309806))))) (node (node (node (node (node (lf 90117) (lf 100067638165556) (lf 90117) (lf 90117)) (node (lf 100067236438150) (lf 1153059504457252902) (lf 100067236438150) (lf 100067236438150)) (lf 7986667543) (lf 3424567)) (node (node (lf 900803498022609030) (lf 7896071253637961613364) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 132504104607889) (lf 9445363544462503018504) (lf 132504104607889) (lf 132504104607889)) (lf 6778560549) (lf 6641512492847125954576)) (node (node (lf 86321931657349) (lf 792718755695558664) (lf 86321931657349) (lf 86321931657349)) (node (lf 2056381) (lf 6493992585651732906004) (lf 2056381) (lf 2056381)) (lf 70926084186217) (lf 7379400274593406222360)) (node (node (lf 1269787) (lf 1130494775867523092) (lf 1269787) (lf 1269787)) (node (lf 4899512329) (lf 9445561719338782097446) (lf 4899512329) (lf 4899512329)) (lf 115457138711704186097745982) (lf 7822284264148849655836))) (node (node (node (lf 1409392645) (lf 123158724870216) (lf 1409392645) (lf 1409392645)) (node (lf 59926672416781) (lf 1130511270958104632) (lf 59926672416781) (lf 59926672416781)) (lf 1549291054145536024) (lf 3342661)) (node (node (lf 95118293049483) (lf 112162400469046) (lf 95118293049483) (lf 95118293049483)) (node (lf 64325255864357) (lf 9445480638052814864392) (lf 64325255864357) (lf 64325255864357)) (lf 7986864231) (lf 7084261372214724771856)) (node (node (lf 47832447049751) (lf 1153006725885853704) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953559221) (lf 6493992586751244533782) (lf 12953559221) (lf 12953559221)) (lf 2007157) (lf 1245208)) (node (node (lf 8117414155484147122316) (lf 1130493676490096662) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12249124504285601153036) (lf 8560172052492199690288) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 17248821441) (lf 131951865233436))) (node (node (node (lf 7231862348606289805445) (lf 8855256905078282829868) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1433647) (lf 1130537660042870852) (lf 1433647) (lf 1433647)) (lf 15101304989) (lf 3309929)) (node (node (lf 81604190059559036492267526) (lf 123158187999296) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 65424767508519) (lf 9076861008551869251592) (lf 65424767508519) (lf 65424767508519)) (lf 16175145191) (lf 7084324422609508073488)) (node (node (lf 6715326495144419672198) (lf 1044920335097200652) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953575583) (lf 9445795897723312766998) (lf 12953575583) (lf 12953575583)) (lf 13798700558169410289718) (lf 8264852999531353325596)) (node (node (lf 4362330129) (lf 1153059503383511062) (lf 4362330129) (lf 4362330129)) (node (lf 1843345) (lf 1062950674512052280) (lf 1843345) (lf 1843345)) (lf 3260681) (lf 9371765731446508404766))) (node (node (node (lf 9739988966106397196292) (lf 98967723868206) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 35737416622097) (lf 1108015261108060268) (lf 35737416622097) (lf 35737416622097)) (lf 942187) (lf 3228023)) (node (node (lf 9731940489) (lf 139652339056726) (lf 9731940489) (lf 9731940489)) (node (lf 1405154423445291032) (lf 8707908114877520871436) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 1080994217999302828) (lf 8855301925681393827856)) (node (node (lf 1677893641) (lf 138001057775630) (lf 1677893641) (lf 1677893641)) (node (lf 46734412161093) (lf 8707745998485074772004) (lf 46734412161093) (lf 46734412161093)) (lf 16443580601) (lf 7379472334386467536924)) (node (node (lf 1315106069726666756) (lf 1130538757407031332) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 7852433477) (lf 9003074085033454960744) (lf 7852433477) (lf 7852433477)) (lf 3260709) (lf 95669054717996)))) (node (node (node (node (lf 1161938600137375748) (lf 1474612) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 3154485291) (lf 1130511270421233712) (lf 3154485291) (lf 3154485291)) (lf 135254360342678) (lf 3359035)) (node (node (lf 2885804043) (lf 112162266251316) (lf 2885804043) (lf 2885804043)) (node (lf 1080969475564863632) (lf 5534689829625983565832) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 15638241445) (lf 85771570872336)) (node (node (lf 117108257235077) (lf 882790748243132424) (lf 117108257235077) (lf 117108257235077)) (node (lf 2056383) (lf 8560036929110215540756) (lf 2056383) (lf 2056383)) (lf 13577380161132323242032) (lf 6346391613663047041048)) (node (node (lf 1302683) (lf 882790749048438804) (lf 1302683) (lf 1302683)) (node (lf 15638012101) (lf 9445615762534310641702) (lf 15638012101) (lf 15638012101)) (lf 140754603163838) (lf 7822320292945868685340))) (node (node (node (lf 4630683653) (lf 1671244) (lf 4630683653) (lf 4630683653)) (node (lf 103915728511141) (lf 1130533261190987832) (lf 103915728511141) (lf 103915728511141)) (lf 1007691) (lf 3211609)) (node (node (lf 95118293082253) (lf 109964048269376) (lf 95118293082253) (lf 95118293082253)) (node (lf 134702591025317) (lf 792708308590264328) (lf 134702591025317) (lf 134702591025317)) (lf 1908967) (lf 9371657637358869921808)) (node (node (lf 84023517546408279848181766) (lf 1130484879725854732) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12685058205) (lf 8707655918795945803798) (lf 12685058205) (lf 12685058205)) (lf 13724904574675183108148) (lf 7379562404179991855128)) (node (node (lf 34636696838159) (lf 1130504671606538262) (lf 34636696838159) (lf 34636696838159)) (node (lf 15906480269) (lf 9445615768031868780592) (lf 15906480269) (lf 15906480269)) (lf 3195139) (lf 100066161770526))) (node (node (node (lf 2617319431) (lf 8855301941074556616748) (lf 2617319431) (lf 2617319431)) (node (lf 61026049777679) (lf 1130533264412213352) (lf 61026049777679) (lf 61026049777679)) (lf 8523620447) (lf 3244399)) (node (node (lf 1187857) (lf 112163608428616) (lf 1187857) (lf 1187857)) (node (lf 101717107859607) (lf 9445831918823750402056) (lf 101717107859607) (lf 101717107859607)) (lf 7449976939) (lf 94567664025616)) (node (node (lf 1677910037) (lf 85221547294732) (lf 1677910037) (lf 1677910037)) (node (lf 12819226783) (lf 7231871364596804927524) (lf 12819226783) (lf 12819226783)) (lf 17114783959) (lf 94568469331996)) (node (node (lf 4362313753) (lf 1130500274499485732) (lf 4362313753) (lf 4362313753)) (node (lf 13758963857) (lf 9445831945212029468728) (lf 13758963857) (lf 13758963857)) (lf 3195149) (lf 8265006123018195828766))) (node (node (node (lf 9740205143287027277830) (lf 7527136368864564609070) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 62126769446957) (lf 134150821412974) (lf 62126769446957) (lf 62126769446957)) (lf 1925351) (lf 3187075)) (node (node (lf 1204243) (lf 698134917183275016) (lf 1204243) (lf 1204243)) (node (lf 12416639157) (lf 792723697592205326) (lf 12416639157) (lf 12416639157)) (lf 13503584177088541573222) (lf 8855337954478412857360)) (node (node (lf 466969) (lf 138004279394318) (lf 466969) (lf 466969)) (node (lf 11953940565911115702276) (lf 8707908128071660404772) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 140753999134904) (lf 94568469331996)) (node (node (lf 98967590576260) (lf 1130504672680280102) (lf 98967590576260) (lf 98967590576260)) (node (lf 134704470319301) (lf 1108015258624966764) (lf 134704470319301) (lf 134704470319301)) (lf 3211559) (lf 112161729380396)))) (node (node (node (node (lf 1138823) (lf 123157516910646) (lf 1138823) (lf 1138823)) (node (lf 11745452171) (lf 1130533260654116912) (lf 11745452171) (lf 11745452171)) (lf 6510272537) (lf 3350935)) (node (node (lf 24740957921293) (lf 9371909858729212428340) (lf 24740957921293) (lf 24740957921293)) (node (lf 12148170899) (lf 8707538817509052563464) (lf 12148170899) (lf 12148170899)) (lf 16443547845) (lf 7822122127965194256400)) (node (node (lf 6641530511650192507012) (lf 1062934733338279944) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1400987) (lf 8560117993903508357140) (lf 1400987) (lf 1400987)) (lf 16175177905) (lf 86871619387416)) (node (node (lf 1946329101) (lf 1062934734143586324) (lf 1946329101) (lf 1946329101)) (node (lf 15638012041) (lf 9076861025044543668262) (lf 15638012041) (lf 15638012041)) (lf 70927023611969) (lf 7822338307344378200092))) (node (node (node (lf 11074084997) (lf 1966192) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577741) (lf 1153022670079524920) (lf 130304007577741) (lf 130304007577741)) (lf 1810587) (lf 3318163)) (node (node (lf 112710479093893) (lf 9371864829330008408128) (lf 112710479093893) (lf 112710479093893)) (node (lf 9002857885867424759972) (lf 828737105609293832) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1892519) (lf 100065222246416)) (node (node (lf 87421443301511) (lf 747682759690207244) (lf 87421443301511) (lf 87421443301511)) (node (lf 8523358271) (lf 9445561710542689075222) (lf 8523358271) (lf 8523358271)) (lf 16443547829) (lf 109961363914776)) (node (node (lf 12751986842) (lf 1130531059885998102) (lf 12751986842) (lf 12751986842)) (node (lf 1679561) (lf 9076843016143592292400) (lf 1679561) (lf 1679561)) (lf 3285391) (lf 6420241643651337650206))) (node (node (node (lf 10134560903) (lf 109962706092076) (lf 10134560903) (lf 10134560903)) (node (lf 96768768688294) (lf 1130538761970434152) (lf 96768768688294) (lf 96768768688294)) (lf 1843297) (lf 3408241)) (node (node (lf 1140973577) (lf 139651399532616) (lf 1140973577) (lf 1140973577)) (node (lf 7010591510958326464662) (lf 6493992581253686394892) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 13429734148749317144620) (lf 95667175669776)) (node (node (lf 1677910025) (lf 1153059502712422412) (lf 1677910025) (lf 1677910025)) (node (lf 96718788228421268288241712) (lf 7231916400593078714404) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 9372058511608756486326) (lf 105563585773596)) (node (node (lf 6510092317) (lf 1130511269615927332) (lf 6510092317) (lf 6510092317)) (node (lf 1080987069563076752) (lf 9003074065242245660740) (lf 1080987069563076752) (lf 1080987069563076752)) (lf 3522835) (lf 109961766567966))) (node (node (node (lf 84122371432581) (lf 105564793733166) (lf 84122371432581) (lf 84122371432581)) (node (lf 11216124826914795126800) (lf 140747891277934) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 7852597349) (lf 3383707)) (node (node (lf 7748434236364146507923) (lf 698139315229851656) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526453) (lf 1153018270220419086) (lf 12953526453) (lf 12953526453)) (lf 13503584176538450182190) (lf 116557896908816)) (node (node (lf 101715094462601) (lf 138005084798990) (lf 101715094462601) (lf 101715094462601)) (node (lf 1026937276696404100) (lf 9076861023945032040484) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 1040507) (lf 95667980976156)) (node (node (lf 1368103) (lf 1130531060959739942) (lf 1368103) (lf 1368103)) (lf 134704470204565) (lf 3326247) (lf 1409068)))) (node (node (node (node (lf 872488965) (lf 131954281152576) (lf 872488965) (lf 872488965)) (node (lf 24741897609229) (lf 1107982275759226928) (lf 24741897609229) (lf 24741897609229)) (lf 5704851481) (lf 3195205)) (node (node (lf 81000833945388945089052676) (lf 7896071254737473241142) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 31339638579237) (lf 8707601867903835865096) (lf 31339638579237) (lf 31339638579237)) (lf 1892455) (lf 86871082516496)) (node (node (lf 7822230220957885309060) (lf 1098963530357309448) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4362575925) (lf 8707908119275567382548) (lf 4362575925) (lf 4362575925)) (lf 7986913395) (lf 109961363914776)) (node (node (lf 846763051944411276) (lf 1130537656821645332) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15638012041) (lf 8560118009296671146032) (lf 15638012041) (lf 15638012041)) (lf 141304358904001) (lf 9371900838335818137628))) (node (node (node (lf 13221601413) (lf 8855220876281263800364) (lf 13221601413) (lf 13221601413)) (node (lf 8707655931444491223180) (lf 1062957274601717828) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 6510321741) (lf 3228003)) (node (node (lf 7527046286980976582794) (lf 9371900858127027437632) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 9002857885867424645268) (lf 9445615746041636225032) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 13282160193960349040712) (lf 131951059927056)) (node (node (lf 118207768879239) (lf 828747552983023628) (lf 118207768879239) (lf 118207768879239)) (node (lf 8523341871) (lf 9445777883324803252246) (lf 8523341871) (lf 8523341871)) (lf 69826975260759) (lf 7084261378811794538524)) (node (node (lf 6509813789) (lf 1098963531296833558) (lf 6509813789) (lf 6509813789)) (node (lf 1843401) (lf 8560172056890246201400) (lf 1843401) (lf 1843401)) (lf 3547567) (lf 7822230222052832739358))) (node (node (node (lf 1237127) (lf 9371909854331165917228) (lf 1237127) (lf 1237127)) (node (lf 1450033) (lf 138004547879020) (lf 1450033) (lf 1450033)) (lf 876645) (lf 3195253)) (node (node (lf 26939175837705) (lf 117661971955796) (lf 26939175837705) (lf 26939175837705)) (node (lf 9076653869361651826838) (lf 9445525676248111906828) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1080994218402152652) (lf 7896026197850478526480)) (node (node (lf 3825410071) (lf 137999715434510) (lf 3825410071) (lf 3825410071)) (node (lf 1153027620231151800) (lf 9002803831672416895012) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 17249001657) (lf 1277980)) (node (node (lf 6510092305) (lf 1130533259848810532) (lf 6510092305) (lf 6510092305)) (node (lf 14430134419) (lf 1153029265337204804) (lf 14430134419) (lf 14430134419)) (lf 3490077) (lf 117658348077086))) (node (node (node (lf 684626317392527492) (lf 123156980039726) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 97318524526737) (lf 1153059509825962102) (lf 97318524526737) (lf 97318524526737)) (lf 7315693637) (lf 3539327)) (node (node (lf 83418980840614172431630340) (lf 738675560167014408) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1564861) (lf 1062977062656868366) (lf 1564861) (lf 1564861)) (lf 62129856946225) (lf 139647641436176)) (node (node (lf 101165338640532) (lf 1130485979774369812) (lf 101165338640532) (lf 101165338640532)) (node (lf 1761415) (lf 8560081975002093977638) (lf 1761415) (lf 1761415)) (lf 2089087) (lf 7822239228152575868956)) (node (node (lf 1324114369164140550) (lf 137999850258470) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 1098995421161226388) (lf 3506477) (lf 123156980039726))))) (node (node (node (node (node (lf 155653) (lf 105565196386356) (lf 155653) (lf 155653)) (node (lf 126455515504774) (lf 828759098861748272) (lf 126455515504774) (lf 126455515504774)) (lf 12618104422856248672278) (lf 3178809)) (node (node (lf 900803498022609028) (lf 105565196386356) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1080961229026328720) (lf 792708304429236232) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 15906709733) (lf 7895891089861657165840)) (node (node (lf 99516339658901) (lf 1130500272620437512) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564851) (lf 7231862348601457147924) (lf 1564851) (lf 1564851)) (lf 62129722695729) (lf 8264843990133075312664)) (node (node (lf 237595) (lf 792718756500865044) (lf 237595) (lf 237595)) (node (lf 57729259970569) (lf 8560172046994641551398) (lf 57729259970569) (lf 57729259970569)) (lf 115457101795695841518534718) (lf 8855301932278463594524))) (node (node (node (lf 2483134469) (lf 131954818023496) (lf 2483134469) (lf 2483134469)) (node (lf 59926403915789) (lf 1044936279022436408) (lf 59926403915789) (lf 59926403915789)) (lf 1549291054011318296) (lf 3391821)) (node (node (lf 112710479093899) (lf 131953610063926) (lf 112710479093899) (lf 112710479093899)) (node (lf 64325255864341) (lf 7231916385199915925512) (lf 64325255864341) (lf 64325255864341)) (lf 7449927719) (lf 7526983229984559317008)) (node (node (lf 84022336846697872777953286) (lf 1153059502443986952) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953559213) (lf 8707601875600417259542) (lf 12953559213) (lf 12953559213)) (lf 1675403390463279156) (lf 95667712540696)) (node (node (lf 1302559) (lf 1130494776001740822) (lf 1302559) (lf 1302559)) (node (lf 14832738501) (lf 8707746005082144538672) (lf 14832738501) (lf 14832738501)) (lf 1157564758318907584) (lf 9372026939125384740892))) (node (node (node (lf 1105927) (lf 100067101294636) (lf 1105927) (lf 1105927)) (node (lf 26941189316623) (lf 1130538759554515012) (lf 26941189316623) (lf 26941189316623)) (lf 14832804045) (lf 3244397)) (node (node (lf 9961448974183116652550) (lf 131954281152576) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 65424767508503) (lf 9445795890026731372552) (lf 65424767508503) (lf 65424767508503)) (lf 16175145189) (lf 7379472327789397770256)) (node (node (lf 7895918115861830975622) (lf 1130531059214909452) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 17114341567) (lf 1153003976569765910) (lf 17114341567) (lf 17114341567)) (lf 16577880279) (lf 8855148809891132719132)) (node (node (lf 6509813777) (lf 747687708499165220) (lf 6509813777) (lf 6509813777)) (node (lf 1974417) (lf 9076861034940148318264) (lf 1974417) (lf 1974417)) (lf 3293449) (lf 7379562407478526738462))) (node (node (node (lf 79791760533807327459983364) (lf 8855256906177794457646) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 62126769446959) (lf 1108015258960576620) (lf 62126769446959) (lf 62126769446959)) (lf 1594336947366314084) (lf 3252619)) (node (node (lf 11879456909) (lf 139654083887216) (lf 11879456909) (lf 11879456909)) (node (lf 1405158271937331224) (lf 9445777877827245113356) (lf 1405158271937331224) (lf 1405158271937331224)) (lf 69826572574823) (lf 105562780467216)) (node (node (lf 3825410069) (lf 107762541953038) (lf 3825410069) (lf 3825410069)) (node (lf 11953868503918762827780) (lf 882795694300626980) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 17248886969) (lf 7527046286976412385308)) (node (node (lf 1315106070263537668) (lf 1153059504323035172) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 5704818709) (lf 9076861061328427384936) (lf 5704818709) (lf 5704818709)) (lf 3309861) (lf 98967589650476)))) (node (node (node (node (lf 1106053) (lf 105565330604086) (lf 1106053) (lf 1106053)) (node (lf 11745468587) (lf 1044931880975925296) (lf 11745468587) (lf 11745468587)) (lf 6510272597) (lf 3391803)) (node (node (lf 93468824273035) (lf 8855392017465150701620) (lf 93468824273035) (lf 93468824273035)) (node (lf 3691421747) (lf 8707529810309797806088) (lf 3691421747) (lf 3691421747)) (lf 16443613413) (lf 7084252365015470014480)) (node (node (lf 117110136316053) (lf 1130511267736879112) (lf 117110136316053) (lf 117110136316053)) (node (lf 1466539) (lf 6789194534027151147028) (lf 1466539) (lf 1466539)) (lf 16175177961) (lf 7084261376612771282968)) (node (node (lf 1269907) (lf 1130511268542185492) (lf 1269907) (lf 1269907)) (node (lf 13490495625) (lf 8707908129171172032550) (lf 13490495625) (lf 13490495625)) (lf 2105473) (lf 8855337961075482624028))) (node (node (node (lf 4630814725) (lf 1736788) (lf 4630814725) (lf 4630814725)) (node (lf 97318390243469) (lf 138001058218040) (lf 97318390243469) (lf 97318390243469)) (lf 104576584825608356753915930) (lf 3277145)) (node (node (lf 112710479126669) (lf 7822338327135587500096) (lf 112710479126669) (lf 112710479126669)) (node (lf 134702591025301) (lf 9445525674049088651272) (lf 134702591025301) (lf 134702591025301)) (lf 15638257831) (lf 94567664025616)) (node (node (lf 87421443301523) (lf 698140415009931276) (lf 87421443301523) (lf 87421443301523)) (node (lf 12684992669) (lf 9002803823975835500566) (lf 12684992669) (lf 12684992669)) (lf 1675403389523623988) (lf 7822284261949826400280)) (node (node (lf 52228882882575) (lf 882790749182656534) (lf 52228882882575) (lf 52228882882575)) (node (lf 121509793800333) (lf 8707908134668730171440) (lf 121509793800333) (lf 121509793800333)) (lf 3219847) (lf 105563719991326))) (node (node (node (lf 1543626759) (lf 105564659515436) (lf 1543626759) (lf 1543626759)) (node (lf 105015240155303) (lf 127553751597160) (lf 105015240155303) (lf 105015240155303)) (lf 6510338079) (lf 3285391)) (node (node (lf 9346855575561) (lf 116561655005256) (lf 9346855575561) (lf 9346855575561)) (node (lf 135802102669479) (lf 9445840926023005159432) (lf 135802102669479) (lf 135802102669479)) (lf 137454793089194) (lf 7084333429808762830864)) (node (node (lf 13745439023113) (lf 137998105427980) (lf 13745439023113) (lf 13745439023113)) (node (lf 17114325151) (lf 8560036937906308562980) (lf 17114325151) (lf 17114325151)) (lf 16577781975) (lf 95667980976156)) (node (node (lf 6509797401) (lf 828752501791981604) (lf 6509797401) (lf 6509797401)) (node (lf 15101173905) (lf 8707908145663846449220) (lf 15101173905) (lf 15101173905)) (lf 3244301) (lf 8855301933377975222302))) (node (node (node (lf 9740205143287027277828) (lf 7822284274044454305838) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 62125695672337) (lf 138005084799086) (lf 62125695672337) (lf 62125695672337)) (lf 133056612319460) (lf 3219847)) (node (node (lf 1543675923) (lf 1130480481410842632) (lf 1543675923) (lf 1543675923)) (node (lf 12953526455) (lf 882802288551657486) (lf 12953526455) (lf 12953526455)) (lf 13503521126143666995246) (lf 109960827043856)) (node (node (lf 3825410057) (lf 129752774836238) (lf 3825410057) (lf 3825410057)) (node (lf 1026937276964864197) (lf 9076843009546522525732) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 135256306679992) (lf 7379481341585722294300)) (node (node (lf 125355869642884) (lf 882796796832153638) (lf 125355869642884) (lf 125355869642884)) (node (lf 117112149942421) (lf 9076897092324469669996) (lf 117112149942421) (lf 117112149942421)) (lf 3227943) (lf 116559775957036)))) (node (node (node (node (lf 1204363) (lf 1490998) (lf 1204363) (lf 1204363)) (node (lf 15772016811) (lf 96767426019376) (lf 15772016811) (lf 15772016811)) (lf 5839069209) (lf 3473729)) (node (node (lf 42334217707533) (lf 131953475846196) (lf 42334217707533) (lf 42334217707533)) (node (lf 16308936883) (lf 9445408580458776805384) (lf 16308936883) (lf 16308936883)) (lf 16443547813) (lf 8264843985735028801552)) (node (node (lf 7822230220957885309074) (lf 1130533257969762312) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 2056363) (lf 9445561709443177447444) (lf 2056363) (lf 2056363)) (lf 141303419314353) (lf 94568200896536)) (node (node (lf 85837127663780156267462668) (lf 1130533258775068692) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15638012101) (lf 9445795906519405789222) (lf 15638012101) (lf 15638012101)) (lf 70926084087873) (lf 112160655638556))) (node (node (node (lf 13221568645) (lf 2080894) (lf 13221568645) (lf 13221568645)) (node (lf 130303739076749) (lf 1153059505665212472) (lf 130303739076749) (lf 130303739076749)) (lf 2056403) (lf 3514795)) (node (node (lf 112711552966797) (lf 7896161332227578953792) (lf 112711552966797) (lf 112711552966797)) (node (lf 9002857885867424759956) (lf 9445561702846107680776) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1908841) (lf 105562780467216)) (node (node (lf 100615985504407) (lf 1130494775330652172) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228309039) (lf 8707745990788493377558) (lf 4228309039) (lf 4228309039)) (lf 16443416757) (lf 116558433779736)) (node (node (lf 2080612377) (lf 1062934734277804054) (lf 2080612377) (lf 2080612377)) (node (lf 1843405) (lf 9003074054247129382960) (lf 1843405) (lf 1843405)) (lf 3350935) (lf 8855211861385427648542))) (node (node (node (lf 11208302727) (lf 112161729380396) (lf 11208302727) (lf 11208302727)) (node (lf 104465417232554) (lf 1153049058358591592) (lf 104465417232554) (lf 104465417232554)) (lf 17248821469) (lf 3457393)) (node (node (lf 26939175854089) (lf 116561923440716) (lf 26939175854089) (lf 26939175854089)) (node (lf 9076653869361651925158) (lf 7231862344203410636812) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 110016382146554406048989228) (lf 7822230214356251344912)) (node (node (lf 204823) (lf 137998641561614) (lf 204823) (lf 204823)) (node (lf 141300197695665) (lf 8560081973902582349860) (lf 141300197695665) (lf 141300197695665)) (lf 17249001717) (lf 109961632350236)) (node (node (lf 4362280977) (lf 1044925283906158628) (lf 4362280977) (lf 4362280977)) (node (lf 5839167571) (lf 9076861041537218084932) (lf 5839167571) (lf 5839167571)) (lf 3277077) (lf 9371846796239801221150))) (node (node (node (lf 110510650499205) (lf 109962840309806) (lf 110510650499205) (lf 110510650499205)) (node (lf 11216124835161333678096) (lf 140754333728878) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 7047258181) (lf 3408255)) (node (node (lf 1220629) (lf 1130484879457419272) (lf 1220629) (lf 1220629)) (node (lf 12416622745) (lf 1153022668266995726) (lf 12416622745) (lf 12416622745)) (lf 1974385) (lf 117657408552976)) (node (node (lf 101715094446217) (lf 138005219033102) (lf 101715094446217) (lf 101715094446217)) (node (lf 1026937276964839556) (lf 9445795905419894161444) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 2089211) (lf 7822230220953321111580)) (node (node (lf 1324087980348203014) (lf 1062940781927301158) (lf 1324087980348203014) (lf 1324087980348203014)) (lf 1098999269653364932) (lf 3375405) (lf 100067235512366)))) (node (node (node (node (lf 1409359877) (lf 1572928) (lf 1409359877) (lf 1409359877)) (node (lf 26941055082509) (lf 1130538758212337712) (lf 26941055082509) (lf 26941055082509)) (lf 6510157849) (lf 3227973)) (node (node (lf 81000834017446539126980612) (lf 105565330604086) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 29140480991253) (lf 738665113061720072) (lf 29140480991253) (lf 29140480991253)) (lf 7449944167) (lf 6346391609265000529936)) (node (node (lf 1237015) (lf 1130537656016338952) (lf 1237015) (lf 1237015)) (node (lf 4362575917) (lf 9076843000750429503508) (lf 4362575917) (lf 4362575917)) (lf 16577896691) (lf 116558433779736)) (node (node (lf 990878240020267148) (lf 1130538756333289492) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1679437) (lf 8707691961886615994416) (lf 1679437) (lf 1679437)) (lf 141304358772929) (lf 8855401011470265925660))) (node (node (node (lf 11074183301) (lf 95669054717996) (lf 11074183301) (lf 11074183301)) (node (lf 8707709976289488486540) (lf 1130533261996294212) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 6510321693) (lf 3178857)) (node (node (lf 7527046286980775231620) (lf 8855401031261475225664) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1499191) (lf 8707908112678497615880) (lf 1499191) (lf 1499191)) (lf 1621353597059760200) (lf 1179664)) (node (node (lf 118209782161559) (lf 1130504670935449612) (lf 118209782161559) (lf 118209782161559)) (node (lf 8523341855) (lf 1062931982814380054) (lf 8523341855) (lf 8523341855)) (lf 69826975031351) (lf 7379409283991684235292)) (node (node (lf 2080579601) (lf 1130537656955863062) (lf 2080579601) (lf 2080579601)) (node (lf 1974473) (lf 8707746009480191049784) (lf 1974473) (lf 1974473)) (lf 3178761) (lf 8855247890182446678046))) (node (node (node (lf 1368199) (lf 139649520484396) (lf 1368199) (lf 1368199)) (node (lf 35737416622125) (lf 1099008061853302892) (lf 35737416622125) (lf 35737416622125)) (lf 942181) (lf 3277173)) (node (node (lf 3288473613) (lf 131955623329876) (lf 3288473613) (lf 3288473613)) (node (lf 9076653868811560468630) (lf 7231952416195958210572) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1080994218402152620) (lf 100065222246416)) (node (node (lf 1677893641) (lf 91269867290638) (lf 1677893641) (lf 1677893641)) (node (lf 1153027620231119024) (lf 9076590807967389319204) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 16577798329) (lf 6420241642551826022428)) (node (node (lf 1351717) (lf 90170356252708) (lf 1351717) (lf 1351717)) (node (lf 1089988771796639890) (lf 9445831951809099235396) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 3178789) (lf 123155906297886))) (node (node (node (lf 7379382255801213173892) (lf 131953073193006) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 106114751783057) (lf 6493884492663606050824) (lf 106114751783057) (lf 106114751783057)) (lf 7315693605) (lf 5756068777307456864272)) (node (node (lf 86321931657363) (lf 1130493675550572552) (lf 86321931657363) (lf 86321931657363)) (node (lf 1548467) (lf 129749754937358) (lf 1548467) (lf 1548467)) (lf 70926084202601) (lf 5829873772398985314328)) (node (node (lf 828746454143238280) (lf 738675560972320788) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 126458200129670) (lf 8707655927592038826022) (lf 126458200129670) (lf 126458200129670)) (lf 70927023792239) (lf 100066027552796)) (node (node (lf 10847144912193109417990) (lf 1098969578946330662) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 9003002017000365523092) (lf 3178801) (lf 131953073193006))))) (node (node (node (node (node (lf 90119) (lf 116560312827956) (lf 90119) (lf 90119)) (node (lf 126456052375686) (lf 1130504673351368752) (lf 126456052375686) (lf 126456052375686)) (lf 14430134423) (lf 3211577)) (node (node (lf 1138699) (lf 7822320306140008218676) (lf 1138699) (lf 1138699)) (node (lf 8855301943827497320592) (lf 1062924286097997832) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 16443580645) (lf 83572547584016)) (node (node (lf 117108525703317) (lf 828747552714588168) (lf 117108525703317) (lf 117108525703317)) (node (lf 1564843) (lf 8560027921910960783380) (lf 1564843) (lf 1564843)) (lf 70926084186161) (lf 85772107743256)) (node (node (lf 253979) (lf 1130500273425743892) (lf 253979) (lf 253979)) (node (lf 7047028745) (lf 8707745999584586399782) (lf 7047028745) (lf 7047028745)) (lf 140754603163894) (lf 105563585773596))) (node (node (node (lf 4630618117) (lf 1638472) (lf 4630618117) (lf 4630618117)) (node (lf 90673421238059478307651596) (lf 1130531062167699512) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 778333) (lf 3490125)) (node (node (lf 86321394720901) (lf 139650191573046) (lf 86321394720901) (lf 86321394720901)) (node (lf 64324987297813) (lf 8560081958509419560968) (lf 64324987297813) (lf 64324987297813)) (lf 7986798631) (lf 7822131135164449013776)) (node (node (lf 84023517546408279848181778) (lf 85221546508300) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 12953559197) (lf 9445471638550141501462) (lf 12953559197) (lf 12953559197)) (lf 1675403390463148084) (lf 7379508360984463310872)) (node (node (lf 2080563215) (lf 792718756635082774) (lf 2080563215) (lf 2080563215)) (node (lf 15906480325) (lf 882802291370393648) (lf 15906480325) (lf 15906480325)) (lf 3162371) (lf 139648446742556))) (node (node (node (lf 1006706695) (lf 7822284272944942678060) (lf 1006706695) (lf 1006706695)) (node (lf 61026184060967) (lf 1153059506470518852) (lf 61026184060967) (lf 61026184060967)) (lf 14832803997) (lf 3260781)) (node (node (lf 9961448981879765196810) (lf 9372026958916594040896) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 65424633159703) (lf 1098953083654619144) (lf 65424633159703) (lf 65424633159703)) (lf 15638241481) (lf 7822194185559232315408)) (node (node (lf 7896026205551422750854) (lf 1062934733606715404) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819292335) (lf 9445831926520331796502) (lf 12819292335) (lf 12819292335)) (lf 16577880247) (lf 86871887822876)) (node (node (lf 6510092319) (lf 1130494776941264932) (lf 6510092319) (lf 6510092319)) (node (lf 15101173961) (lf 9445795916415010439224) (lf 15101173961) (lf 15101173961)) (lf 3326217) (lf 7527136360068471586846))) (node (node (node (lf 9740205138888510980100) (lf 100067235512366) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 62125695688721) (lf 1130538762238869612) (lf 62125695688721) (lf 62125695688721)) (lf 1892581) (lf 3277175)) (node (node (lf 11879456905) (lf 96767426125872) (lf 11879456905) (lf 11879456905)) (node (lf 1405158271937314840) (lf 1062926485256241164) (lf 1405158271937314840) (lf 1405158271937314840)) (lf 69826572574767) (lf 9371810759746200797200)) (node (node (lf 3825410057) (lf 138001863180302) (lf 3825410057) (lf 3825410057)) (node (lf 11953940561512800755716) (lf 9076680879959936892964) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 140753999134952) (lf 7822194192156302082076)) (node (node (lf 10773348927599370608644) (lf 792724804284579878) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 7852433429) (lf 9445831971600308535400) (lf 7852433429) (lf 7852433429)) (lf 3326245) (lf 105564659515436)))) (node (node (node (node (lf 1138821) (lf 109963377180726) (lf 1138821) (lf 1138821)) (node (lf 11611234443) (lf 1130531061630828592) (lf 11611234443) (lf 11611234443)) (lf 5839167561) (lf 3506491)) (node (node (lf 1155085) (lf 116560312827956) (lf 1155085) (lf 1155085)) (node (lf 3557187603) (lf 9445399573259522048008) (lf 3557187603) (lf 3557187603)) (lf 15906676933) (lf 7379400270195359711248)) (node (node (lf 99516339626117) (lf 1044920334828765192) (lf 99516339626117) (lf 99516339626117)) (node (lf 1466523) (lf 8560081965106489327636) (lf 1466523) (lf 1466523)) (lf 132507057856689) (lf 7379409281792660979736)) (node (node (lf 1269899) (lf 1044920335634071572) (lf 1269899) (lf 1269899)) (node (lf 1908937) (lf 1062940778907402278) (lf 1908937) (lf 1908937)) (lf 70927023743073) (lf 109961632350236))) (node (node (node (lf 9463472261) (lf 1753174) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577765) (lf 1130537659237564472) (lf 130304007577765) (lf 130304007577765)) (lf 1810643) (lf 3490139)) (node (node (lf 112711552868493) (lf 7896125303430559924288) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702322458773) (lf 7231952413996934955016) (lf 134702322458773) (lf 134702322458773)) (lf 2023655) (lf 95667175669776)) (node (node (lf 100615582834835) (lf 738675560435449868) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564735) (lf 9445525681745670045718) (lf 1564735) (lf 1564735)) (lf 16443662517) (lf 8265006119719660945432)) (node (node (lf 10671571094) (lf 1130511268676403222) (lf 10671571094) (lf 10671571094)) (node (lf 130305886822541) (lf 1044931877956026416) (lf 130305886822541) (lf 130305886822541)) (lf 3227907) (lf 123155906297886))) (node (node (node (lf 2617368583) (lf 7527172396562072010796) (lf 2617368583) (lf 2617368583)) (node (lf 855780697969082534) (lf 138004279443560) (lf 855780697969082534) (lf 855780697969082534)) (lf 8523604055) (lf 3342703)) (node (node (lf 1140973581) (lf 123158724870216) (lf 1140973581) (lf 1140973581)) (node (lf 135802102669463) (lf 1062926485121253388) (lf 135802102669463) (lf 135802102669463)) (lf 1941613) (lf 7527055287578597376016)) (node (node (lf 31337759301653) (lf 1098963530625744908) (lf 31337759301653) (lf 31337759301653)) (node (lf 1581121) (lf 8707610890496253411364) (lf 1581121) (lf 1581121)) (lf 16577781943) (lf 98966515908636)) (node (node (lf 4362313745) (lf 1130504672546062372) (lf 4362313745) (lf 4362313745)) (node (lf 16174915729) (lf 9076843027138708570180) (lf 16174915729) (lf 16174915729)) (lf 3162383) (lf 105563719991326))) (node (node (node (lf 84122371432583) (lf 7896071250339426730030) (lf 84122371432583) (lf 84122371432583)) (node (lf 62126769446929) (lf 135250333057134) (lf 62126769446929) (lf 62126769446929)) (lf 1876069) (lf 3416479)) (node (node (lf 82814444134824463330082835) (lf 85221278072840) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12416639129) (lf 1044931877552914446) (lf 12416639129) (lf 12416639129)) (lf 13503584177088541573166) (lf 9371846788543219826704)) (node (node (lf 84122774184073) (lf 10402775054) (lf 84122774184073) (lf 84122774184073)) (node (lf 954875284611965060) (lf 9445777891021384646692) (lf 954875284611965060) (lf 954875284611965060)) (lf 140753999036600) (lf 7527055294175667142684)) (node (node (lf 125356406513796) (lf 1130511269750145062) (lf 125356406513796) (lf 125356406513796)) (node (lf 134705007206597) (lf 9445831973799331790956) (lf 134705007206597) (lf 134705007206597)) (lf 3260711) (lf 123156845821996)))) (node (node (node (node (lf 80273610948740) (lf 139650191573046) (lf 80273610948740) (lf 80273610948740)) (node (lf 1417261) (lf 138000521347120) (lf 1417261) (lf 1417261)) (lf 6510256201) (lf 3522881)) (node (node (lf 42334217805837) (lf 139650057355316) (lf 42334217805837) (lf 42334217805837)) (node (lf 16308953267) (lf 6493992579054663139336) (lf 16308953267) (lf 16308953267)) (lf 15369543845) (lf 85771570872336)) (node (node (lf 7822230218758660702340) (lf 85221278859272) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 2056347) (lf 8560172037099036901396) (lf 2056347) (lf 2056347)) (lf 16175145137) (lf 95667712540696)) (node (node (lf 103914386137229) (lf 85222084165652) (lf 103914386137229) (lf 103914386137229)) (node (lf 13490495625) (lf 1153012772662788134) (lf 13490495625) (lf 13490495625)) (lf 17249067233) (lf 7896161312436369653788))) (node (node (node (lf 10000375941) (lf 7084333445201925619756) (lf 10000375941) (lf 10000375941)) (node (lf 6936768500368374268044) (lf 1044942876092203076) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1728667) (lf 3162467)) (node (node (lf 7526974222789667537028) (lf 8855392024062220468288) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 9002839869819446395028) (lf 8707745983091911983112) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 13282160193960349040712) (lf 109960827043856)) (node (node (lf 118208171548823) (lf 792718755963994124) (lf 118208171548823) (lf 118208171548823)) (node (lf 8523341879) (lf 9445615753738217619478) (lf 8523341879) (lf 8523341879)) (lf 1103514964915290292) (lf 117657945423896)) (node (node (lf 2080612369) (lf 1130533258909286422) (lf 2080612369) (lf 2080612369)) (node (lf 1974477) (lf 9076861030542101807152) (lf 1974477) (lf 1974477)) (lf 3449251) (lf 94568603549726))) (node (node (node (lf 1122439) (lf 116559775957036) (lf 1122439) (lf 1122439)) (node (lf 104465417232550) (lf 1153059508886437992) (lf 104465417232550) (lf 104465417232550)) (lf 17181712604) (lf 3482023)) (node (node (lf 3288473615) (lf 117661435084876) (lf 3288473615) (lf 3288473615)) (node (lf 9076653869361651925142) (lf 8560027917512914272268) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 132507057873069) (lf 8855247882485865283600)) (node (node (lf 31337759301641) (lf 137998775795726) (lf 31337759301641) (lf 31337759301641)) (node (lf 869299194305118384) (lf 8707655926492527198244) (lf 869299194305118384) (lf 869299194305118384)) (lf 16577896681) (lf 117658213859356)) (node (node (lf 6509764625) (lf 1130531060825522212) (lf 6509764625) (lf 6509764625)) (node (lf 14430150867) (lf 9445795923012080205892) (lf 14430150867) (lf 14430150867)) (lf 3277079) (lf 112160789856286))) (node (node (node (lf 110511187370117) (lf 116559910174766) (lf 110511187370117) (lf 110511187370117)) (node (lf 11216124835161333661712) (lf 1130538762775740532) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 7047258149) (lf 3441023)) (node (node (lf 46732801187861) (lf 698140414741495816) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526425) (lf 1062957271447273486) (lf 12953526425) (lf 12953526425)) (lf 62129856946281) (lf 123154966773776)) (node (node (lf 828746454143238280) (lf 140754333728782) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1761481) (lf 1153011673151160356) (lf 1761481) (lf 1761481)) (lf 2056435) (lf 98966515908636)) (node (node (lf 1324114369164197927) (lf 1130533259983028262) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 990909030104334484) (lf 3391789) (lf 105564793733166)))) (node (node (node (node (lf 2483101701) (lf 116561655005256) (lf 2483101701) (lf 2483101701)) (node (lf 59926672416805) (lf 1153059505128341552) (lf 59926672416805) (lf 59926672416805)) (lf 1549291054145634328) (lf 3260741)) (node (node (lf 86321394720907) (lf 7896107283534492270646) (lf 86321394720907) (lf 86321394720907)) (node (lf 33538930286629) (lf 9445471630853560107016) (lf 33538930286629) (lf 33538930286629)) (lf 7986815079) (lf 6420178585559972954128)) (node (node (lf 47830836387863) (lf 1107970729612066824) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094074925) (lf 9445777882225291624468) (lf 4094074925) (lf 4094074925)) (lf 16443662547) (lf 117657945423896)) (node (node (lf 990895282651873428) (lf 1153059503249293332) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 42336231399437) (lf 828759095841849392) (lf 42336231399437) (lf 42336231399437)) (lf 17248952545) (lf 117658213859356))) (node (node (node (lf 13221666949) (lf 7822230229749414133804) (lf 13221666949) (lf 13221666949)) (node (lf 8707709974640019669132) (lf 107762542297156) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 6241820749) (lf 3211625)) (node (node (lf 7527046286980976582788) (lf 117660629778496) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 31339772796951) (lf 9445777875628221857800) (lf 31339772796951) (lf 31339772796951)) (lf 1621357445551800392) (lf 139647641436176)) (node (node (lf 118208171532435) (lf 882790748511567884) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953575607) (lf 9003074039953478221846) (lf 12953575607) (lf 12953575607)) (lf 13798732086116386390102) (lf 7526983236581629083676)) (node (node (lf 4362330137) (lf 1130538756467507222) (lf 4362330137) (lf 4362330137)) (node (lf 1646737) (lf 882806689416904760) (lf 1646737) (lf 1646737)) (lf 3211529) (lf 98966650126366))) (node (node (node (lf 1122313) (lf 7822230230848925761582) (lf 1122313) (lf 1122313)) (node (lf 26941189365777) (lf 1130537662727225452) (lf 26941189365777) (lf 26941189365777)) (lf 876647) (lf 3342709)) (node (node (lf 3288473609) (lf 139652204838996) (lf 3288473609) (lf 3288473609)) (node (lf 1515577) (lf 9445561705045130936332) (lf 1515577) (lf 1515577)) (lf 1080994218401956012) (lf 7527136352371890192400)) (node (node (lf 204821) (lf 137999849668622) (lf 204821) (lf 204821)) (node (lf 1153027620096901296) (lf 9445525689442251440164) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 17248985321) (lf 6641602571436743295004)) (node (node (lf 1315079681447600132) (lf 137999716040740) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1744981) (lf 9445840959008353992772) (lf 1744981) (lf 1744981)) (lf 3195173) (lf 131951999451166))) (node (node (node (lf 900799099506311300) (lf 139649654702126) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 132504104607919) (lf 7231754255613330292744) (lf 132504104607919) (lf 132504104607919)) (lf 7852564549) (lf 5829855753602429288464)) (node (node (lf 99516071190675) (lf 747682759421771784) (lf 99516071190675) (lf 99516071190675)) (node (lf 1548459) (lf 1108015258624950286) (lf 1548459) (lf 1548459)) (lf 62129856913457) (lf 85772107743256)) (node (node (lf 101165338640520) (lf 1130493676355878932) (lf 101165338640520) (lf 101165338640520)) (node (lf 1646665) (lf 792724801264680998) (lf 1646665) (lf 1646665)) (lf 115457138711704186634747966) (lf 7379562406379015110684)) (node (node (lf 100617059360903) (lf 1130537658029604902) (lf 100617059360903) (lf 100617059360903)) (lf 1098999269653250196) (lf 3244337) (lf 1425454))))))
set_option maxRecDepth 524288 in
private def p18531 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdf231ac4a1188518c62388c8e8c4f1284620406d894201b205fc04b017d189627d8c828c33012c6364195830a06522bfc5730afd16162b985848b0315cc2c045838ae6160a309c381195103be30c80ee8c1b18d431345c78c26171a17cc66f05f1174e33786248b97193433345b18cda172a2d3c66b0b4d119631d8464885b18c421642f98c1a0be2077c5d301dd002e2d8800a8b5f16bc00545a78b4e002a2fec1890bf91c4623e8710985301646144c31895a30c25fac18917e903ce0c680f28b0f15d42c345898aea16220cdc189033506760c4819c834706240d144cd8af213320d7c18b035d321e2578c8698df016463740bb8aea02ea104c05d0411329e1d48370994304b400b4c8b82e6014c6534c3f8702328261ac173186909062508c3f03f508ee11d82ff04811f2e07a817a8c5f1dfc33884248c1f10b417c860f0c5d175e0288c8b0bae1f2a397c3810e5d32ae22d84b89873035c61c4ca980561cba63dc48f18f5329e01a80808bb7176c17c860f8c6a183a652c299022d328e02a84b0988330bc1238c409887091c27f8c42994300ac2c586550e5d01b60368c3f987e12f2397c47518c10fc61f8872e993f092c0fc4c9d894231f264dc0cd00cd32660018066992300746484c97859a18a2168c2d10c5132561658628992712846364c7588ea127427f84ba896312c463a4c9182ba01a2647c505097532366228068991703b40a88128991331240314c8780b610241be414f80a2053a642c5510c5102fe16180bf00d9199606285cf8cd6173a325c6650c95320e111847b074213522f4c5e904e5193e27685f38be6184c3274673834e0322305c6730c160be2640c0ed02a20f9401580fa98ff154416c43ff82de02021fdc3fb085e0ffa2fec447033917a62fe85e898fb0b040fd4c7b807631ea315c24309d9186e30d83e50cda18ac21244d589961352275c2ad02290f662be84ea875b122401d838b06e20dcc1d6801707b210e263dc3af06e131e609e817e98ef0e2c26446398cda18e42324c53809601b62538c5280d701ac000806c98eb0b341034c7380420da210ac21506313116622861a98e300843bf4c6f895a30a2636c24503f131ae32184bc98d302fc3e54c6780420d9a632c24703f11dfe23f83e306d10e361c6877e98c70f5c205451d8a3a124c2364c6187ca0da2319c2c70f95171631985c498bf12bc16dc05706f90b6616c830505b531762f685d18cca174262dc011001a050a3e5c4a100a207ea0a7c0ed029e0b040fd81290baf17bc15dc64d0bad0ade15d82fd056d18a602e86288e8704dc2054661820e111c1fc453f88ca14fc31c866d0cc1195e442831b063a2102271c8310b2620d226fc03903d5044e078811288d3138c23484de8bf3195c2fc41f1892e07c2397c3ed08711c161a382d28bef1c142fb4711804a08940f147058cde19d233dc1db03ae1cc208dc11b0e09184633d82f90c321842334c2c90cee180e33486028e0b1cbc38281b70e211cbe0de81c90e851c363e5872f03b60714386472f8f961c440e1872e8f9706f40eb81d50f951c061a581b2834306240d046fd8e0207540e181cf0df91c0662d8701036e1c3262dc1bd03921cea62cc18f031202da32dc66d0cb5315e107801698ab09140624c53858607ea628c2450d99313e1a0835686a709e41a9452b8a5631362f1865d8c9a1972625c301062608da624c6170b79311e03385df8bbe311633685be8bff19942ff4c43897631060fc8c3f8c2e18f22fec66b0bf930f634581bb0d35266e51782a113351dfe01a83728a4311b42bb852108710d4e13d868b0d6a06e434d433186620d4a39ec2c3101d1c0e3bf873d037e1c0a61dc1930d1530e60d3869a8a3f15dc28f84388c0b0a8423b802903c9162e23a8381097902fe17185e90cd6181205dc34d0b15003e05d800f017d30de1a481348363062c0d8411b83ae07440e286fc822b0454008811a86bf00cc1aec495055607ba042c35f05f60d72041c085001a020a61ac053010516b601f836e8b57002c2d685aa986712241b64c3189161322617c4ff093a12fa616c47703c530ae259820498530b2c1034c2787d60fbc21c4c25895a081214bc2970631308e1c7862d89560df22d9c5e70c0d10862d9862d0841303e0c48c0e8c13193430443b38082005a1bac37507660dca610c63d0c9319ac3244c1f880e10e260ec97112de10e260dc5e70c7d306624b804106e118863198620982f145c1444c158c56179e33685de8b6b16d42f3408d831e0232609c65506d13046326862c981f10e418181a2981b03c40a14bf588862fd2085c32d033d0406080810b002d302e1068254833f111c0cf4c0583123012604c5750b15082625982088b9b19942e645d58c9a1752322c6650c89301e336861a8c5312cc103461d86ce1914332861c8b6f16dc3144c0588920c9c0d04c038c4218cc2f247d5884219c630d866d0c5502d622480b48cab186c336863e8ca3142c33886730ca116e62dc86548ddf1bbc0db87d497f30bc45fc4c01861a09622ecc66f0bb12ffe195810517e504d60c5813503612ff624983728c6f177430bc66b0bd116ee33d83530b76185a2d4c5a90c6e11920d9c18b03652fee1eb83f897f30c8c1ab4bf788ca18f43358636816b062405a8bf5865a06820cfc189020e067a5f9c189033d) (ReplayFast.packedGroup 6 0x33640fc46c797d612942ea861703f2092c57f40b5816a2f1466d85170baa002c56184ad0d8e01a42e18609071e18a461884c9057a2dcc24382e305462fb2363c4ad06fe30c42648b7308de121c3148bed057a0a8c0f285b38b660b8a2eac00b158609360238afe816b31f466d80b5071e1c6a114c6c70706334205ac00b158602d4590801d19b6145c07282f7182e0a2c10b822d04522dcc1268b9315fe012c66980d300c508a605a8b210a2e039417b8c17051608a42ea8b4118de09622eac22d16e6085c0058ac3003a336c076856317da12041f382a703c60d4e2ea80fa816b336c05a82f70e4502d61a98cdb0a2e03940058ac3051633740058ac3045a2dcc00f80b5042e065c66d819f02e22d04024856317da12040f185e50b8a01a41bf83830b5a2f521a9ccdb01ca002c5618cdf19c2338c17b8c1719aa0d4a671c2f7195933860728cdb19be0bdc3808c1699bf002c5618cdd99aa1a0266dc00b02d22b0a66cc00b1586007c2f885c500c6335e0058ac319ab034c57f4cd380162b0c00f85bf0bce078c240856317d933462448bd4999f092c624c067189207e2666c5bf180e3182656c0e50a2e0a2a63ecc7d18a22f5263ec4890d8d31460058383158530e61c18bd48f97002c0b18ac28e1719942de46c786fe12ac64946a187160dc213bc22d04ed01c602780708b5f009410e81e2840700ac15081e48253014463e407181120344335400b872204a45db807117ca080c2d7800b078a2092038c07116e6002c24583930d4116be0388b7300160dfc2d78be509161a86255869d878a13222d7c07116e60dfc00583810b5d174609880f28b5f2f541dc8c1884ef122c0f640998bce3312038c0710016032c0948bb715fe02645a080e315d2009410e85af17ca080c61685dd0bc2185c2ff8c8f04ee2e4c1a8836a8b5f0e5c1dc8cb086d732545e2435f86e61114138c62d03bb0f5c21c4099823a2bfc0ee800b019604a45db80e315d208ec10e8155034e0264590827102ea2f141a887a9195a1f9a138c1af0e150266044821d004a0134076819306bd01c65ea800b00e2038c574407182522edc0168483043a078c2ee85e10b9e17342ff800b019604a45db8aff011202645f5824904e206e4003400b8016014c0948bb70b5e006401a8033006200bc5ea8b7316422ba411d83e5043a17440388be50c5a101c10e848314ce298c0f185e10bca2bfc2ff862101a20dac21c8beb0d8e0e74124844104e613d41e94071870201c22e8c37f00e116be00583910aff014c03f42bf854218142d982e6840713fc5f540f98c120b9a005c39100ae002c6098ae88017002c57f40718906078c6018368801704a45db80d101f20afc0058057006201ec0948bb700e205d410181b1178a0d445c9834b06863142005c1a502522edc068808916822c8407681510046013400585af0576174409280c3057a090c122820917250afe5a0812918722eda10cc49703dd03e60418129176e03440478b4101f22c840188175178a0d440d381af0d4602142c6821904430c941ab8307047908660948bb701a22d040d383510d461f2c5b98a6114ca1a741108219057e2fe40f542bf865e0d0419f83450d3e1a843558249057e18442bf47cb81a2023c0ee821d04761a763618cad0d3903e60a48129176e03440448b41009a03b401187cb032603e45b9821d06bf02642e685ae81f32d04076835f17da0f9c32680f88ce719cc5a04ccb8736324e28b84c8990300d440fc39700fd08ae24b81ec825308ac5c9805502522ba401780e1194904a61158b930c520af402a8ccd16422bfc044802301ce0e4431d80830802052409e8b41009a03b464981288457039c1158be50726207a61dc22d03d9207e40f805319022bfc03f802f15d2033c35b481f84562f946408ccd1642015c255839319960df45ea83e508160f5c40f422b8942320457f8ccd1642333c5b98033187e2f5424b81ed045a08ac5748b210336033c61d4ccf8942013c23b84bd0c7a185c0fc824b17d53206073837f19022f941c08bd500ae00d403f4c8181ce0dfc57f804f199a2c8428b8ccf17aa0f9402b84ab00fe1324019802f090e2dcc5748bed07f60a9c0448c81168230d415b80cf0da9320601580ed0c9a3202667c0e700ae332a666c0e70062015c6524cc980ae33222eac5d50bc5332e01a839900fd33261c9807e90230b7c16c82c11021331e082832b08922fca652c39100fd1806016836903ca0f7c652429d8b7e16f42f3861703ca078c0fc81fb063e0a74105833505f21804164436580560d92064c15b05c9031e32a8458800f032400380c6998b18fc25b4cc3849213b2235c46b09b519ce02686729983195425b4cbf868606ca1b2c3e506c932760288c9c8c37186c309471f881a106438f4cbd858e100c2eb4cbb88ea12f265cc475048132de23984bc996b11fc1b44cb388062d72658c035195f12241b8466b848a19aa101c1b106920d2c1014cad868606c2609c02f00fd2ff61f28c128983015403f44bf86e20dbc24983f888b3130422c84be87e70fcc5fe4ca980ae18b2649c2bb0015304e62e84750056304a647c04f1925320e25081f898bb11d425d4c4388e61302620c48f06e11d5604f80168cdf168c042466d88860672335c0c518ba07e2333c4430ea90d361a681b28c9b1754005463b8966)) (q (ReplayFast.packedGroup 6 0x16e6193859d85ee16e2228c2f718b9088611087d30e662fc42ce850b0dda06dc33384508b73168c1ad450b84b6174a228c4570b1a114433c85b90a15167636281b70e061d8a2c1c4430b3a115a113c2610416134404b822688a30cf422885828a1716341da850b09a2232a5f8c7330fa608841e18c6b17e20bdc193887504fb0d0413e835698d731dc2cc8c6a98ef0bdc63b834506b60c9c5f84c7785ee021413e8c6b0ff131b6082819a98d72fc460288d30672114442988cf1196163c2688822981b12440f6470586821c122fac20b0be9016616580591819208e130870e8e671f4c39981bd03821bb41e1882298cb0bcc1ad4c5d864e0d6a602c0ad18091c1613e8bf88cdf082c13082268ca7165c22b44d983fe1c1226bc4d909ae11b22e9c2f70cdd088611087d28853194428584290ba6194a622c32d0156066c07e810300de005c62b808c815302a46224c5189ce160a622c0a1002d31060e388ce844308840e388cf0442070c0dc86ed15fe1e3a110c221115530c608683f897eb110c5fa8bf3006e028c07e801695ff0cb42218afe97ab0bdc1ab46ef8b461bbc3c885858886115a110c58517aa30c4110828117db233c0e286ec844330e446781bb0f1e0c941ab83070dda2fb4055819b044208dc081849103dd30e60e288ce98630bdc2c24c038b4223425f8c8cf03761e3a5f6c8cf0dda06ec3c7810517d702ac0cd4be58b420bdc0424bd58b0a168c3818bc505ee021414086ec978b06dc3c747c5821a0ad2387c4e70ca10f761ee81988e07110c2d184568b0b1ccc0a481b50382161438188cf0cce2bfc3c746518ca2160a381c1bd0dd9174e2e983a28b0b0c9419687030b0a072c0dc870e8b0b1cac0da87c4867f15cc29e828d0b090bb619f82ed06b52ede1eb83f497270c1c11c411182222fca2c2c6110b092dce29e858096830c7c21f809701ee0652590c44108ad2bfe05581a08423123c11b821109b52ba601f8c409587110c0d04a67890616ba532c03303d9298e1c98ca88b67021c15185b28407011c06a806282c3058410185df00d52986016808718061dfa0ccc037023206240cc84388f97007c06d8c4705351cbe0b6870b81b201aa339c02102da32343bf401d803a3244622872e8ccb0fa465a46198b8a190c305c4a10979180616081a70f5517d630585f5044d172600e838318c113c601c81ec83bf0a840ef4353892e0d4a277c48918ed1396241860088b700f424a82af03dd0dae01d836e853711dc2d741f1804201a2001c00315fd026623b849d09fe02642d7400b893a12f2001c00317ca0dac5b98477053607c45748beb093a002c561845b08bf006c0238c9a86d70dac14d81f115d2002c56183ad81b205a4035436b875a2f541c4836a875b17143218beb00062f9424e858a86d7000c5f28beb0b8a190c14d849d092e306402083a506e612f40018be514ce298c2398bed07d610e21a9c04106e50a6e0058ac300060e1c5f241f180062f940058ac3070e07c2126c35303c907c60058ac3049a0a6c0018be503e22dcc23b83ad17d612740058ac308b601a214dc00317ca07c45b9847717d612741b5829b08b71714635436b80162b0c024804b16822e4c0b3836a85370eb40058ac319ae019a0f8c00b158607c45908aff008e324457f8beb00062f9424e85bd0b8a0a6c3248643176e13fc25d845b198507c657f8039075a07c422f8bb683e3002c561804717d6000c5f2849d09fe092406a80670b8217142ff864304e6317425d821717aa11cc0f882af17d9117e0058ac3008e0eb414d80d300cd0a6e01c85c50c860a6a1f9c24b19050eb60058ac3003e00845b98bd5092e0a7e1c480b485372fac0018be5093a08b40f6846f097909d62448395016908a601f83f2816b00ec653408b89121a82003c4a518c9000e05a8bb717d6002c5618aff049203540018bc5000e185c2e7808b172631bc339400780062f14114800b158602d45db80d5008e16f42e4806700c609d45748089000e1f2c590400784ea2ba41bf800b158630e41148489007e001c1b88b73073a087404e427586fe1f2c590803718a22f542448ca68453002c5618019003e00745b98b21000f122c15481ee8007002c56180b5176e03545f5870b15d2001c00c8003003e00845b98bd5091605b411485bd00d60dfc653422980162b0c06a8249008e1992003c00b158602d45db80d517d609240238ccf0b7e16f42f386170c92022c5c9838f000e117c27a850118622fc45b9855f010e2fb2045c4a50c31021e1518228800f02d45db8beb14ca2984124800b158603543858047199e16fc2de85c10bfe173c00380c5011609d428084f5071e021c30b85e715d2299c5318451067a13942c08c6d0cea2e4c02e8c3116e60eb45ea848303ca0a7c14d82f884eb0d4413a445f89de117c278470b80162b0c05a8bb701aa2fac1248047003602243858ccf80162b0c0b680628bab129400d80cd199d08a624081e4816b002c5618229016a2f5424484ab0d8d02d60058ac3016a2ba400d85d519a2188c2e38cd382d201a2668c38f0a2e002c56180b515d2006c3bf8bed090e09da63ec517182f0e3c26446c78a2e31da13bc4ab099102d60058ac3016a006400f827716e502d666d85170baa2fac0058ac3016a2e4c25286c70b7a01a41bf84ab09922bfc245824b16e6) (ReplayFast.packedGroup 6 0x28fa08cc0db0036190c2e2870b00ce05b40ac804b144226b464a89ec822b05140c68189031e0ecc08a892f08ee007c08c863f0c86179c2e281e50e660a640a4815902c624b4494803f02250466617894a822b045406d818f031a0ecc08c85c50c8630bc4ee4119803606340c5870b00ce05240b68159009627344d0847d1389045614d80990bca171408a4059828a01642df85c5180e190c22c81510b15016608c81df00b2301c31f8c75022b252c22f896e80b3008423a861306d21dfc1ef8059075a24ea02cc11501b61c2c033814900b2012c0c489fd09d6260202cc059022b0624494894f055a04540a4817100d2012449640598312062c385814902b20a7402c8115055a26ea14ecc9512f104660ef88eb120e046424f84a1123e12c447f4119804e11d40c68189097a30fc31f88f3180e179c1b4877f14ce0f7c48d88fb055a00f408c41df88ea06340c481df097a30fc31f8643180e179c2e2829d11d623cc0138a6706d21dfc47d83df123600f4157c2af0231077e24e82cf0b7e077a167c18d031e301c2f3861302a2116432185c5053a23ac4798a6711f600f400b429d804205b4385873283bf245c397894a82a3127c24e8509122e31c45358a6f0aaa29ca0a2c9370bc228340a28a0502a2240c1c3816d0e1616fc2e285e70c86077c504858b093a28520efc18d031e1d9400b4151828a077c502830106120d5c0a841df8bc2283403080c50702187c428415182d606340c4818f0316054437e801700ea1a020a8c18d031e01dc00b41458f1a05142f08a0d126e10dc0a889e70962286c64a89a70816077c1bf863a83bf1e4c0ef878a82a31e4c00c814905be239c49b8183094210844d3817302e2240c4c2838700961c2c00e85c51412190c020878b053a27220a2c5e1141a01840c6818b02a205140a182bd05960b3c4f38a1b11961a143c982410f16012c31f8903180e1eca465c18b10a221561bb822082a305443c6485186fe0e045048839891e1d8a0a8c9a70bc2283449b815113ce10862108685870e0e04481861f806a2822210c4a10f2624dc25e81df8c7e190c60385c50f66240c0ac870a82a3269c50681df006a00c465187b31412261450d861f07020f940a884030841077e4d38437120605642588a1b0816100c31d83bf03be1a123d9c0350062282430989848f2711d423b8a09008227223c5c49f09791d96020803f139218144c24763874e0dc23aec16d00d1178603085df89560d962868485182d077e066896081270b0c40140618f1a018450889370126077c504427389ee12e20efc03f130a00d44818041139200640b18961008e033438885df00c5024e030893714221e3400c8189086610dc1b0847b07420ec40ef8225139200cc01e8903130a0fdc1c181630b920f9431187930b8e024c032804712c1077e21983610762018449b8a1107420c04189823d10a903160c5822080c309cc3c68061122600cc4ec8301062608f40ef8a3b128e299c2f085cd00321d8c0188a59018a0c24219843704aa25b4124875d07ee0d8c41c40c5831602645248393044101861398301062608f43c681df147600644a3806113b200f40628a49070a264c101c96d008e0072062ca3b0706264c3b285bf180e264c51d8189086610dc1fb836507ca0e3c42880970f1501861018a670bca17142ee85cf00c2117c4b6406181b6018452c896d01120924062420394ce17942e2820283bf00640208035007e1d8c4ec89131326077c3b2414d80920534031476582c6080e101896c83bf251c2df85e703c60a6c0ef8481149228a42b18a5c8ebb0224068809c8bff306c388427386260c2412a827289a70b2c62d447d8596050a139c76504e611f42ff88fb01b60c04189823d0f1a232c27d87630fe20f14356447d8bfe0c04189823d0f1a1d9446584cb0ec613ec23e87110bc2191426945ff86020c4c11e878d0eca232c3b18301062608f43f18249124d09ce1808313047a1e343b288cb0ec62344497847d09f600640c4818b03c617842ff892704921d743d981b704e52346219878d006a0ec41808313047a1d9446584fb0ec6234438885e10c8a17fc31289650492034413948d1806a2f144e848cb8ec6252c0c484330e96232c4cb803f07622f1451f48cb8326252a3b2c78d06020c4c11e818d031210cc0c783b3007a0ec44658a3f1296265c1d0822303261d92465c433031e06341d983b10f1a00cc1808313047a132c27d88d111d6232c615893291a3088c4688bc587421faa468c22311a230ac4f648d1848e1f8a465c247094a012c327c64f03f11d8e4658763128d232e10e822313b121d643a8249048a27e243ac433086e25741238c1c8fa7179c31f84b88f1b06340c780168ec7087c49747338406249a0a0c48f091a0fd209fc13f0282005a2c4c137035d160e09b81b0844308843e98583188222aa12bc54b0b11094e12b830704a51bbe1958c6c8dd7152c2c34679820e0fda2e9c44317fd160e11087d311560f0c0e186ec8443174c3e98733044219e42c1878d036e0f0c37546798fa61ccc11083c10b05174e3e9873304421c0c2c1c2f70b06300c04245839872234414186ec84431f4c5f88bed17e21f4c11085830ba508865f882210ddd199e018807e8ba72f1437645b9868216e2110c22109ce1f4c3998bf10dda21d40db83410f1e))) (q (q (ReplayFast.packedGroup 6 0xabe00e8075141a053451b8685007227542418037131e00846668066829b00940c4818f00760ebc05e8c59046a27540a6868513e1053600f80cb009601ae03385bd0c2e001c526401d80ea009400e8021003e08cc187401d80ea00740a68685007600dc01c8a09147e13fc03580d512c9053603a801d004a08cc4f6804b1412259406a814d00cd08ce247829e829b282443a82ae803b01d40128189031e0d84119801d001a01141d58199017a032c10b823500ce17244e484eb055d0076119847506c201d40a689e700961e3401b801d1309053643a814d008e0abc06a8066855f16f42e286170c86320c157414d92ba05340258634829b10cc21b8c1c80d7062c4e8898b08ee28fc24e84bb0c7e190c2f385c50c0a01ac0a68a210292134c4d6430f83522742126c39d022b11d41b3407580b2017412683090626093c022800d004a0a7403a89f1138a279c499811513d90a761c4883880eb01640228075142a29344ee894b147e04561c287ca80eb04546258059008a01d418785f10b8a019c14e824b0fc60e7c23e83850c3d0e7e506838514110c3e252800703f2092c4b042af93e227e463a89ec851f0e24147429d92d20e144b2424d849a283449b805912c201744f38045004a0a742ea8a14853b0dfc1c28a09051f0e9c60c424d80b2017443a830900b20c4c02e824f00ea017c14e41a9807206a2119c3090626086e12a8614840b0f8c447409180820242101c2330756003a0d6c13d02f506ae28784ad01b906a6248823503d906661d58c5883070bbc10340ef84b20a22048c22f1819009601282af040a28ec12689d9005a00941bf83b319a60ecc1018993049a2764012838f1492081451d8483005a0dfc4748317031a060c0c48437031616fc60385e706d20d9c0f28c2d07be10fc1f08299063e06644a3821b012a0e7c04b80910b560a3c4b6830f0d1206ac07781a9085906ae0d581ad0c1d0c3e1df8024840700941c78a49040a28ec1bf8202849b081451d802506fe093400c8033007a244c4c9838f1492058c309830f0c46171c03283b3808e25b2187c24d0066244c01c8947019a25b2126c025049a0e3c524424d804a0934157c391122509361028a3b08ea00941bf818d0312063c0108017008a016c00e89b51326056403485bf180e0da463883df055e2972102c389004b00944b640c589020a9c1264025804a031402d89b4818b062c0d387b081370b042d940618916324a012c2051492009451d8381018900960c7818d002e0c3c4a3818f031a0ecc4ec8025006a00fc489899300c20e744b68089019a011c0ae819300c6026c2e685c080c300d44898313061e0c040c7818d076608fc0308947040a29240c4896d019a0e1c2584061861e01841028a490316039c489838704410f4e1dc8370861f08145248313031a0c040c4818f03160c3c07180e5122608841c28a3b076600ec1d4866a861f0814524818b061e28ec3c6802f12260e14110430f80760ea462c42b986260c040c4818f016e003c01c8238840b0f4c102869f122508161e9820513ea09d451d8313061225b452c825904960e0c3fc420587a609d451d831306020c24219830f086e12b410282550d0a145c01c8037099227644c9848714ba0ae41fe82a707d2201a1e9c3d3122612ac0308517031613bc51d838304410f4e030851706260c0418480e701061164362823f07a6167414546c58a2e0c4c0c68301061210cc0c783b107661224363823f095a1b0612c82848d3f038c609468f831a063c02b80168d0b06340c7805d002d19ae11c80bc8b93120c0168c4703c5169e03585bf180e1722090c04b00cd030e2e7861703ea030c09085a68c2b017461545f98bf218522f4c2470bd2001a22fc45f11dd19360dc868a8bc30b043fa40fb8c9a03ea22fc05900b623dc481805d11fe09141848313049e01d40c580e9034e1a7a06ec485099101d603a8937019e258203ac0dd01ae249a02cc06100b2051403a4397809e19aa0a2c48f006a0e5c3b140758bc201640a28313060206240c5878d006600c411b868508fa117c497897d01ba064c34580750d1d117e02c878d06020c4c01982370d0a00c40a2845f043a24a222fc301062601643c68033046e00c42f081450312062c22f893f0d8201dc34746c1927e10cc21b83f702be0f9438e468f87020882342c18903161ea43a581b5036e1c5403986ac88bf087422f45e18bc2250c02c81450d0a0c4c184825518551a165268313061227c41288247031a06240c7874d002e00c40c9898e8c3f250c10e89d488fb11f449f4509806205ea275c9c5048a2562258c6e90d1e025c362447d843a274222fc1930e951166019878c88430a8c3f243ad8aa20b5a167c04b1912001a02cc14500b217844878313061209544a18969149a092406d829d81d21aba0efc48508d6132208cc11902a21b0c13086e282a3097413286c882331b04368826b0d99045600f801b125d016602c8387022a0514475891711f613fc24e84770fa60a6a08ac059028a0c4c184811511d6245c27f88ef04aa034412481190ff904560c7818d076605141898309070a24fc51f80db09fe09544b28115049204661e286ae822b28fc189830904aa259412487fc81330efc1104059828a06340c78059022a23ac48583b311f6026448b4115828a045449f8119185e) (ReplayFast.packedGroup 6 0x2d92292c01f054607942d985dd0bc6179415e86170cba17142928461190e18a4489812900962cdc03181f90a0e032c12182891651244e5c584f91711243e4878383177a2d8c5e98c8702da007c59a85b3057a0b043148b86921f2ac45608a9b156e0f8c151802d0a4e242e62681e4920f2e845ce84f9173d23fe0e787a68e5b0834242848b04061cb411f48fb898e209a47bc1cf0f45164e2c988e491e7131441948ef956a2ac427c8ab2850b13e454e408586b60214192828491cf239c5f748eb990a0fa2317c3e30c5d142628484c091d32fbc5e38b7517ae0a8c01680870bc6321c3048b4302b60b9a473c3e317ad10762ab85590912131c413841d11ce1c8c590882d081e20bc1f084570f62110c3ad81b707861af2473c41b082a20b441788db88822eda20ec8271062104420e8417105e1c8c41683e107fa22a63d8881183761d6a3f9c4d10fe51f1662685268e5b0bfc17d84c70c1a09642a883e88e5711045fd41418282136c2bc84388c230a4417487c488b315cc105861108b11a8607086a0817b00a405e40c3809a030a38ec11d1021106638e88a908321caa38ec41d082e1cb22c1c5830e12073439c471b8e3a105c38d45838376070437f410d821a14d42c182928b9b04240f482b085270bd42e640ff81fe0a4a468c05b06f9232e259846c90eb21dc206887890a3103445f484f8fb610343ec483980760dc2411cc210971206635a880983b21a023fdc46706f91c7e643856c8173127c1874015802a004405c467f8646313a08dc45302351386082818087b71244270429387b60a4a33ec7fb1879053638f87350826236a08dc11b029a114c08d867f039a1a220a6c14d037619f23fdc1d1038a1ce2167c159059d17462488a6485270a4c2e847ef83b6074c34547e383a61ce23eec1c703761d4a3d4c48f06d9153e018854f01010ae61d0884e80b30ae402c46ad80ae00cc03f436586ca1fdc3d487e686cb1e4c35640ad815a0d923d9c7b30d6a1f2e0e287ac8f67071c34dc1db0d351ea612f86b48d5b1ab4357479384d2098c3f146ad84ba1ab22fbc66f0bee11621a4c34903651e3608081808ecb0a3417c47638e9a206221fc447087d1d7624a85368e9b070c3ee47439026202417088188e6702c4397c103033517262e48af48cd3123429b40b38892040c05945bb8b760aba19fc5350f890676105833e8247048c33440b381660672385c7010fb9199633280168a4312bc29042f984160c7c17c412b8922136a093c015016d00260958009024d1ba61a18bd48da312ac236433f866a139c227833e8cd30cdc29e8669055d1b2609e861518fd1b1e1eb87428a5b12a42a9421980820862293c52d08ba149a362c013001a02e2350c02f09811a56195868e8a5f14bc01982b08d1f041427886ee8c1b18a412c453384260232297c2b10c1a07b226ec49109b9080614885330a5e080210ac57904291a161ed843889e3183427882b08c1b0ac424a82b4874718341d140bb8b1a02ea2cdc3450b3519e62d082848cd710d421883f68b37166c604442984ce0cec27384288ccb04cc0d744d982721362277c4ef10310d6e1a1835a8c770a4416946358652043c058819a80f700bc03d461f805e01f230dc675055d17262e48ade8c1f0f9c011420780aa081a2efc3050365175656d80cd15e504de09b817a8b9b14d408682b68b93033455a45c1860e08fa2d5c1370755169e0998ca08aff06042bf817a8b3b0f5c330458384560fea2a7c0ff002d152614980168a8f09a43f7450f97e6068401b80b889df098c3fd4039807230ea088c32b0221139608683fa840311b4272820105a913ae11d823f041a0a22272c5470a9e11b2269c33b10450e7e2c8839e861f0e1c18744b180961d7223ec3810c35117e1c08cb888b30cec62842338d0a08ca0a6c1bd029902f624080bc82a3098c0a8443f87ae19e21f9c4890d8d0ebe02583f2805700ac63042af866e0eba101c057055d03960728202886f12ac2774433870631c2216c02b0cc90446223811087fb0c9c0cf422b808208aa1ccc39919610fa602e863a87c30d0c2c143b3983231ec11b43af889e2dca1d5c34b03610e961968bf481f702ac37740238112008c07d439f8666139c1328650872b14d46184393836608821c6c5490b0d0d9622481a086bf0e9421c43138096320a187c475198231c2157c3910d3d090660385e709c90666531839309120e340cc8cb0846712241c586a100ba0d7a0ccc44503b905360da81c10d2902f615381e481330b041204045874e136a00ec313061209540228099184a026400e814d1206117c012890f122e13fc24e8685046600dc48588f307022ff204cc01d029a23bc01288ff009e23fc22f89030466242c48b80990bbe243a04cc475070218d2022c01d029a117c01283ab120606240c7800d008a02f410b823511f602641bf8c7b121603742ee86850c2e23fc00389168133053400e845f004a00340cc818b013105360a6868e82c3015c03f414d801a00bc02c40dd805a120c0f14075872a20e200ec01d09560d94012406b8a1a037200ec01d070e007403a802506fe31ec1c18a36803b01d40b0801d13e22834025814d146e0084187806a82c3007403a8a0d029a28dc0c58685006e00e44c789d509060c3c0b082af144a01244d884d30292169a187c0d512d1)) (q (ReplayFast.packedGroup 6 0x11d40108577093e1e2c61f863f1306301c15483ff0efe0f7c3ae89fe87ff11d41c28c72807b12840258a0b004211d41f98a19097a11d431f8643180e1714639842d03e20f7c4c38149007a0aa408b80f102a626a21f9c4750aee0aac24a853707be0da432a860a872f012c527896b094a001c06a85f1072e171464c429f89f617a2047c497011e0a7c4a2408f862a0c0c047828f04790ede2bc85770da10b3e28982ce86cf15e418b84310a4229121acc3a106cd01b6025806c859f15e416742d18af213d427b8915059f08bc26e41f1870a07c2139c47104e50ade29e8a3114020b044df426b862a0c2c128831105aa29144f78a231416290416184ff048e2192119c5790aee125c23641998af215dc0cc846d093632ec6178a4083cf296c63a8a3c8333124424a8199094227dc4ff8505188506663188cb714bd05f60a28a2a81bf1be426886f081a30c9c0cd409d87c611fc294409b8552137a045c1b104410196014848103cd01863d987630d710136029803107fd00ee1bf88eb00c2019401f8035008200ec0fa84a906fe13241f9850d047607d425484c90a1a156402f808b0aba321c026817d04a60f1438a87170d02097c2ea408b82da0594547406586fe23ac0308065005e07d4254837f0992145c2868033047600640fa84a90992145c286805f0aba155c2ac8a63190e151412983c508da020c2668149060e0bfc1ac836517722e045af809b165d01960fa84a906fe132428b850d09ea1564045406183ea12a41bf84c90a1a07d4254837f0992156403080650a2e13d4045c04d013a23ac023838317ae2f6c5c58bab0996022a04ec38315f101360fa84a90992145c27a8559158a2ab45648c8709962a54544804d011623ac551408b849212940fc85f3198501961bf81f506e212a41db84c880c333240fa84a906fe1a7202fc1f50aba155c2548559146a28cc068806106fe1324045806509520dfc51a829f07e6321c119805f15be2e845e48b331706006c167408b86fe2f2c01f8041007600d458a82b716c22ad40b182a7190e017c1e2817d0d0501862ac855d146a0344519806100cb066455a40618ab21574068806104ea017e02f85c880c315642ae80d10aae017c06f8b3302b20e2c135808b073a01240fa84a9053e0a7456f8bc715ea006c04480650b7e16c404e822504462d840308ba084d72f2c01f8041056e05f458a8b61054e1c9a06fc0d10716321a068c55d0ab209ac55a841d1742037c2ac855d1782155c5e5826b156a10cc31185c7004203440908b8308360124168441b8836019220ec1f5095231f220dc15905a30b44599426b8ab215740fa84a904d6332c5d042e78802298a135c0d10aba155c2ac8bcb178211fc0fa84a9073613242868bc7179209ac1018ade84d70e84013861d0c4903462ae8559178207d4254837f07062ad4531855117922bd46498ba1049213241018207078a14341db8adf04a62f1c1d080d10d9d07d606e8285083a131407382890e5a0a2a06ec489090a122c2ae85570ab207d430385e701ba09ac5e38b7517ae0b9c5f7426b81ba12a4142855d098e1214244841d11e6298c2a882070a96321c2e78507083a23cc14285590aae1574263848b090a07d430385e714c615442a585cf01ba12a41038c87083619742808bc305822d3c1738b9081bb12a414285590aae157423784c709161214244841d11e607d430385e714c61544103854b190e03743e2846081bb03745b48bc117ba2eac151821f03c107d614288f3083a1224242848b098e15742ab84a90ab2321c53185510a96081c27c81f50cbe16d413544f9990e13e42e784610a0f2ef459a82c1170d13e65e08bdd16d22cdc2928b8a88c313e42838ba683eb12a41428a630aa2081c2a584c7190e23cc20e8485091615742ab855903ea1774135c41b04d603742e784f90a0e241c1608b7e81bb03745af84fb16ed037606e8711043e080c56d426b89520a145318551040e131c64388f309121214245846f0aba155c2ac865d08c22dd4474826b01b91186280820315ce16bc5b8441b88c2106c5988b3f05ce2c92230cb4716660b9c593441b8a0e106c48341f589520a145318551040e152c2638c8711e61074242848b0aba155c2ac861708c207d43e2c4f90a0e241c2e78b7f0582106e596841b1645173e4068591102d07d6254828514c6154410384c7190e23cc20e8485091615742ab855903ea2e04597890716be2ee4292c15b05820a8c17141f5990e13ec5cb8b4500a207d41608bc883eb203413281f488c3173c30b84a9050a298c2a88207098e321c4798489090a122c237855d0aae156432e8525178e2dd44738b9517de2d0c151852908c204a232ec90716ae2ed45958b7d005a056c04d452589520a145318551040e131c64388f3090a14041018b8f167a2b9c57e80510112034462a42e7805a021a142c8fb11e610742448485098a122c263846f0aba155c2ac890f0a4a0b9c32e8285083623ba142c285153d197656584f9158d106e01683e305461f1404342e78ab2155c2ae846f098e122c2628489083a23cc47d8485121e149455d8aaf15322ae428382a3154a244c2f186090cba149c20d840f05ce20bc2c8854b1069244e38881e114fe085c65645258706244c48b8525178213e45df452582da149248bcbdd09f22f62489cb6909f2) (q (ReplayFast.packedGroup 6 0x106c51c800b00560454528847f147100ae010847b0836023c513806d13e6012c25886730b7e2944603849508b60d64015803915a101b620d8a27011e0aa424a896b14a2011c339403d8836008c04783150616086c507839713e5008e0118a41004600f400c891880cf0fd41ae403d8042008c005808f0aea00f408a8a6d00ce13d4281850514ea285c1aa85a502d2114c317406780ce27ec250830e80cf18a416680b914e100f6011800b08e2023c2bc8577086210d4516803d08da12541fa808f145a15dc2bc8471007a11b424a846114d900f625984af13f601b45384023801611c404784f7093a008c00c803d00ce282c4828a070042026c25d8c070c86171418786130962031c50c4067804600f400c849d001613dc033809b180e02bc0058471011e036c25d863d0c86185c2e2812114861254154836718a627ba090c08f004205b430984b103e2011c4b980c7892a116c06340db944628bc309845b131102be0058023007a13dc29184b5106614642b8409b893a13dc238808f1989019e0058471011e3314486800b08e2023c603865b06b223b4116803909be125414c8067123900f600c849d001613dc2658471011e02bc31f863d180e185c324803d022a048406d890d123a0d6421688ed013623d2090c62b0c29036e08a8c07001611c404780db075e27bc4ff8359085a24d44c1809b845a026a06dc00b022a1274047897312be012c0fd82bd01b504562bb82aa81b7127426585770aea036c257855306ee209a06dc47112ea035628d8638807b023c482848b007a27a2057c00b08e20b42033c3e30a4d0066047830b0031008e00584cf004600cc02b83910d5a02bc20e87fb03d9008e12d849d001613dc238808f062a0c2c011890d097618f430b8067043627ba033c2470625008e0478c750c7a192424e800b09ee132c01184ed004f090c12386151201008e047800b09ee31d401086430b8a009c03380d50c7a192424e84cb0045031e15489828047096c18a830b09da0954123802280cf1aec1de86b6804f096c18a830b019604840338255008e008e30a895e8017023c2bc85770836002c51c8a4b035212441678945055211b4507802713e6126c5278247018e2444019805707221ab401181ee818f036c0258c488017002c1678a3d14b612740638915004228f404780eb14be116c61f899481d71dfc32a858a818f0e4407386ac80330e441c9400b822a031c0758a130016195400c40eb811e15e40758a5b035213742e883db129a24641e483cf01b61ada075c08f093a13fc63a863f180e00640758021004e2454101894881d7006404780eb03da12543bf8a5e81d700cc0754019811e30341ed8019049904560478315061628f45208a0b09220aa44f78251048e189c3fc804b07222432063c08f018e002c0f3849105520662005c475011e002c50b40c78836023c2bc8317086218fc60380c7142606a424889390552148401389e9022a0e7409585110ace0fcc2b740c78c7a185c0638a5b09220aa44fd8c8f12e1031e31f8c0708ea023c24e84ff018e20941c880eb092204ac11a839d18cd03ae48a8613061e03aa063c4ff093a15e418a8577062e0c0c21880c7095e148426b8495047a297c101830f1229031e31e8617062a0c2c2458251018e1194500448b862a0c2c10d40c7862a0c0c1858251018e144411e89f70406091c1898914818f106c04785750916280c2be8829072215bc0638900891715d4123831310021fe42be839112490f6e2bc83da88ff10c421a83f508c104ae2bc812a88df130c2364465848e1ffa230c3e310590d6601383588557125422d82ab0cd614da1aec3e311990d4e271881c85a3023c25b428f8616022a119c2d50e7908ae161881483d7039c04140eb932a116c52f40bf811e209a057c3150606038c073823c81230b041a8880c811f0dfc04782d10d5a039c1bf80eb011e0b44048803300ae0204356831506160c4421a820304aa023430a8017015e153c07f80f318be05cc1dc83c5183209aa057c315060607ac0f7849104790246356841b062a0c0c51c822b183202bc07381450479023e075841b0af20c5c21883871472125c10c82a90a4227cc529808f0122292c1198479017e2942047c41b011e08aa119c387083603ac51c8233149e10c42bc8317092e148452982a913e6126c1bf835304320a3c52584cb017e0d7452840bf8532116c1558991144e058c05f435d87be0a6428d85290b521962168c0eb08360dfc488890d04320d4c16884730a6a2472168c0eb121a125c1548901046624642188579062e1484490849b04320a641bf8041051e0b4448a86470c8a132c30484650a36247422d835d121223d4161816505c50b4648c8c19073a08ac10b84970836244418a8303051e02d411e891505a21352075c38101d5107618a83030d5a080c04080e7011a08f400b80ff03d503ae20d837f062a0c0c185838312221ab407584911496038c07383c5149e25ac4a28a0f04aa08f411184fb049220ea075c41b070624441bf805700661ab415481ef13e6008e14c808102920c54071896b128a023402780170a9e03ac4c883e50045106e24583b687ff091c3fa42a98af215dc46542358af2137426d8235073a23b40138114818f0e142bc831708620aa45008521092212544fb89ff0a0a031c21942a9870a) (ReplayFast.packedGroup 6 0xc0c2188575086a00e40b7899117e600b451c83f707ca223436a8775112206dc27387bb0e02217a01cc66702f500b64c8800b13ae0c541818035028a023c52583a9128a08fc0c982250ebd00060008055005600e4488804506aa14640738c3500f600b2022c00100aa00ac01c891112d6293c24589f30406283c2528071128900e600589d7003e156c5298169149e128c013803913e6012c03185bd0c2e07e4125896a807310d401c402d862a0c2c077402781a625aa002c94518f6292a000c001070e04aa000c045000a00ac095800b0ac2156c06e80270406001c0008951140202644f14001800e0374005849f097218fc00085e7015e271a003c4ff0a0a296c1c081451481000624f805701ba18fc31e85e70c2e323c31980eb007600b406a829b03c62534000800681ab002c4ef89e109960352075c00b028a03ac2d7895a81d70e044a0402d801626dc4ed8173053600b44a4402781ba096c18a830b04a224044908919123a128427f80270a3612e43fe863f0c7214442658914815f0a6c49a4045800a096c24540058056001402289e90ab60c54185843507d2102c12a82cb0411011607585750942011448285610ab6286450e851b070e20a425e863f0c7a18e430b831309d2285a022c1a3025612841c08a0b00ae00d40a28a17142609cc31f85e70e2224e41d4802d02ea023a002c02b034603ac1aa85190ac2156c05784a102560e1c02281eb01ce05240b9817505120a2c1218217043617ac2f785e70576078c0008005005226744bd8955034e0b1c092421b83f201440278956808b128401585190af22474490851b0702243448c821b0bce18fc1398915091e011210dc4a1017a23d401f829d122a132c5fb8272815f00ac2ad812b086a0e041c3803913de02bc48041a38016272c095800b07020e1c4e988fd015f015c01a80ae82570c2c1c940eb8ac20376005847708e6278204cc29b09421f4a047c431086a12fa03dc4351946102c1f44067801623f410f89148077002c033803b13b5019e10f821d1291017e0058315060608dc63d812a80ab1594015403b844624c201cc3e9192a102a01bc493055100b6071861e805700ec53d830b062210d402a8a470056270c205840307d2280c16e82c7113e0e041c18a5714c62492015c055148e00ec53d802b00b600b452b8c6f1406129c01b8383124a05cc0f5807b12ee287c0388952806f00ec53d8055005a295c25585790aee11b45238431086a121c0338a78805b002c4f28a47090600b40158577093e0e040758c3f0b1629e44cf863f055a03c40b88c07048200e401b83df0cd2086a02ac03b00aa119c25984ab14ae017c02d808f0076015425984ab00be280c06e80991249023e0158387124a00d40b983d300f9017e53d8a571406270c20182c70bae023c2b34055807629ec00589e5086a015452b847700be1e2c31e86170346270c205863307d2280a0d1c03b00aa017c0158099124a03746148a0281bb002c4f28a7b14ae11dc3c5801f0c8617140258cd28133322c015405f807629ec02a8a57093e00ac21a8387124a015c0a2837d14ea29a44bb840b04e6325431e8a030c2e092c02781f880ab15e42bb80dc807700ac16f803b00be295a01dcc87138600ac01d89251946280c250805100aa0e04523814514ea29a44bb84cb09ee092c3274055990e0a3a01dc02b190e270c0ac800b13ca007c1c3804900d2171432184770c16325c501402b8016279451a802b124a015452b84770076321c4e18387009202644758a02807700ec02a8a7b0ad2295c51a800b13ca00ac4928a0318a608b42f583850bce291c302808f8452267a01dc03b0c51015602a856b090e0eda02ac5790aee12a40fa846c8077015401d83e906160c441d68c870add015601d82a9146a002c4f2802b124a007c243848914f2291c04385e50c4210ca01dc30b06220b5464382d2805728d418a830b0622068c50f802b00aa014c4bb824f1406270c16982450bc100ae0478a03005615bc11982a88057023c50182350076023c50182350af2295c1c08a47005615c211ac30b01160aa4643856f0467121c2b540dd891211b2047c1a3011e270c0288a35058215e42bb8233095e08d406e846c846b15e452b857108be14745234233938607cc51a843514f6102c201871c811f28d40d18a1f011e17bc2e58c8714f6129c161856f0af215dc31684ab0802150c28d8a79090e11b2047cc8714f6129c0478a74834708cc5018a3506160c440d1805312ee270c16981b10c01068e0738a3500162794181843106221a7c0d1807e8467039c51a800b13ca0c0c21883110d4213040d1c9530062267c15881a30542064c3a7422d86160c4429c82328437291c534800b13ca0c54181843112a608fc1d88225057107de2548285099107b6053875483cf1c2438c81b90dfd06a6133833b0e1d066619d845882831344269412b862a002c11c4121864e0d5a08ac3450b32114206dc53509c9036603c8180818f033c0698a80817f2a1c06c8ace81730bc433f40af81ce01fa04ec28317c9026e24e827280f7038c03d408f8586091c0fb406d890200b4485809c80830334031403d874e12341b683ef07d614440a04039805a0da2015c4af0a39008e020849706e9002e0058389017d00662d380f28017008c005841b00322442005c03d0046))))) (q (q (q (ReplayFast.packedGroup 6 0x2400f803506160c0c2ba80570089007e000802b000a002400f80550aaa018c1c0826a80c715d4414830b06220b4c407843508160adc4104055800200240158303061615d402b80550062011202ac00b06220c0c159803b1015007e005830308620c4421a804d0562007c1fb80550076201c643807a80ab013421a8431003e0fdc005831106060ac418a85770a6e123411c8055005e009c1d88c0f0fca1fb43f587e90e960d8c07b898c80ab0c0c029830b0aea011603f83570786169200fc04d00a60c0c1858575006a023c03f8357079a1692004c005000200ac2ba804500c600240268555003e28044f58983093e059461f82bf13de0d3c01a8055011d007e004804d00c6128400f8075006a023c0be83a9145a24f42ff8272803f0c441858009009a002c181855505aa018c18a801f00ce01c401a808f028a0ea44ca8999047e24ac27b8225108501c64c683811141019e16185551339007e250860502ca0a8461f85e30bce182431f82e3058615545228145000609cc53840098616018c00489eb134a056c00f8983045201c44f7401f8c0a0a842f1860905c6155400f400986160c441698063001226ac03389890aaa32f45184075931230fc5114067861608a40388a2280130c2c004806712f608a44d780718702022a033c60502ca0a842f1860905c6155416189be801315d421a815b0582014464e845f0bde0aec30482e5069e16942aa840b001200d411483b5011d0026522840301ce00240e186da80c7002c4e384a1139e15d403389a3009a25fc0b28c3f13a600d4047855513c60b0c03185ef03f6013c4ad40638c12018c17240678942002c160805108be274c114897f029e155420189e2808b0014000800b01ba01144e789c70942019c01d804d13460b040288c9d08be185c4e9863d097205144ef84f713b5019e00589cf138e019c4d1815b058231a2033c4b50e3d01160008005096a1c7c0224063869e01561da85a4808b0004002830b0116039c1c0804513d628b451189ab02fa128402882730c7a185c0fc824b12c50116188800b06060acc02289ff13f627bc151814513ee13dc44a4045861606c4005831106060acc2508045137a26e44d782a302d605144db84f704e61b5c3de8641038603e2022c4a102b60b0409485ef0c2e182431e82e300ce0a8c0a28a6d04e6297a002c001005610d400280630abe156402a803b009a011202ac001000a0154015851500c6157c2ac8071010e01d4005831506060c2c0738275047e1b0203ac03500e9021e002802b00aa145403185590002157c038807b086a10c41fa800b06220c0c159888e80f70c4418582d500160c0c159807b07c628bc4ff809314ed01ee188830b05aa288c4f78093148901c6005831106060acc18a830b086210d425686a1040e06ac264823f05ae122402683f5076200ec607806d147a252403883e314bd01c641f8775012e2222036c88b1082134444a4063800a00ac02a85150002002c1818431062210d4031890911fa07dc2af82b3123a0a8c01684ad099212241fa8205121900b6490890906160c44016890080c7001402a802b00021454005806302560e0c21b89d280c7145421b855f00160c4418182b3061601c40318a4307060e4a031c2a310150156002805500c5019e51182a31485018e015800100da157c0058315060610c421a83b7091212141fa823900ce2864031890514160f8c1c1888680cf002c033807100f6274c03ec383104d01c6038882680f701ec10f8a3d14be0e0c530407b8fd21f9415183831485019e005890911fa019c210891c80e3288c1c1890880db002c181831100d9015600280010056002c181831100aa01b62af82b280ab00ac000800500e2014c2af8303086210d402a8489006a0e641b983f902de01f4056811280ab0c2c18183570ab215dc2af80550af215d403685a5098a11ba036c07b00d902061a88a2280f70c2c181835700f501b600589cb14322874505851b00d901ee005831506060c2c1db82550786121411c836480e300ac21a85590089015614c855f007600c41818431086a156402a805302de03c4089807d022e02b41cc83f480c7002c50389cb0546286202ac435008b102c531403b801600ec4e789e1054a25fa01dc99b05460a9c4c44027801600ec4e58939044a284a00fc2c514010016000802b004e007c00589d7144e283c181830b0622011400282a1132201344d9848b06ae27cc1698090808b015c0058a27141e0c0c1858311056200c4026808113662fe424589f30c760242002c005091601142aa8a39086210d452883f5040901164f98a2706160c44529802d85aa024a002ca0f0016275c02f87e5043e0874002401f92220c2c188802d0916007c16a402d9222289c314801f13e6294c1618a0f062a0c2c0f98a4f04a20ffa013c001144e00ac1858311005a244401389f3003e294c16a822a803f27cc00589d7003e289c64389b302ae0b042aa85b314a1009e1858045011624440228027070628e2013c2a9144e26cc0ab80490016275c00f849314a2021c2f285c5004e018a022c911190e0aa409583831472124c2b6402d83d600ac000800b06060c4428c80e700ae293c022802d0562042403f404581ce002c4eb8a2706160c441508991006205bc26089b303620b4c4f982c10f82069c4b5402d81ce) (ReplayFast.packedGroup 6 0x76408781ee811b0ca40d9808d060a1732084c32903660234182810903d20bd4158424d83de074c12b824d0b1204343cf840d0f31095e0e981d9021f1c1c08781110e6a103439b424d8dde029c04f824c83df076c36c81ef03b616243f7832b033e0956417840d0de5094617a853500f618442b8856b052a14b2127c02b111507be0ec81db0d0d01ce22d81ef00e60602126c5a7035d0656297817681bb03740ca424985de31e2113c321044d091e13085f4807b0c7401e4241811a01cc12040a984f60492051c1af0266028a046c1b3035e0c1c09681330b4e02a40464245866616ea091c28d05c2048a120c1af025a04cc05480e8847f0a4434a420f841e023211ec443013100f633785f90079084e17f82130a1d08e604a84d10bee109c21440bf890202fa11ac70110fd08ce229835282a3099413186f88233054408c422d83ae1b92115c0f7082620ba111c4090acd087e26888c4843b1e9c2c787a2843707043dc421783ae1aa207bc0f7197e1c8c0e087b0841732fc3894205867615cc3b2411789a21eda051cc5701450046008811682a308140658150827b0bc409e40678b1e019a095c3230255002624980088413128c1ec413f887a10ec3b7405f8416017a07bc13f03b2071c07b8712840f13441cf40f7840e04fc0ec81db0d0e03dc1df871a840f04fc0ec81d30e0d00f618e803c827f04fc39881c10f9d04fe39881d7103204fc07b83bf083104fe39881cd0f0d043e08780a7013e04fc0d7410f821e06bc101813e80bf0c840c2828d00bd043e195810f03350816102887104da20da102c26704be212a101c1b3060e02320a8c26f02a209a441d402d870a00b2100cc19076608e20fdcaef154e033456c4143806a00c41fb412798b60134093814283f315340fa84c883e720cc2c7883483d7119c23540a3802e028c04641e7882e234a0f2c1e50b2a164a0f2c8c90b1e23120f1c26f0fbd0676137826310f906360c6868482b71bcc37883630dd9035605180d4826310bc20540b1827604c2051c0a30161055e0ad81570376067434b4157833a055a0f0c1d10e8d06c61eb84450729055e0ab86a8826304c400b41ab8fc2163c3ef415b82ae06740ad81a78d0e0704354415b82b60ff40ce86f302ae068e20b8854834307140eb8712833b055c0bec1c50f61056e0ab815b0dca05960e386a882bf076c3e7415b83b61f2c0abccbf02ae162440c41578b1219ea0a7c1db0f0d02c60588016828b0d0c06fc5a108a1004e22180b9065a0e945f9801301bd02e6196873281671ba417b867906b50066051842f00321992052c279017100ae0598449035e0294015408585ee1664042413d820a05ea09cc577052d04be1b585ad0cd904ae1a2859918c904a6221865281e718d45ff86ef020a10bc05185a703620c140798664824b0d2c60540a5814a169a08bc1ed0e5d044e249836c80e301c40cf40f9820a03fc37781ed027601bc0bc40f787ae111c0c481b3061610e207ac32d17d503c6097813903d903be000843881d70dc446d40e786de0db400687fa81bf03f433240dd81ea060206dc3a70f51035619681a0818f083412c40c5860a300201dc03b106502fe153852b03c902de36f869103721a92057c56316b5024e1f38029012502b65418225158902662cf8456812703b40624091806a015c40f408f83ce1ec40da81bf0ea5021e175808680cb0a9c032400b8016272a045c31f0339021e1a3820081030d2c12a407b85ea0cfa03ac3450b32095a038c2fb0365019e22581a880c70bbc364405f8bb62d0202ac15f02d205545454053818e02fa028c0df0d950136009800d016d012e06d8c190525011614882e9056901062cb86ea807b0974198403b906a00de2c8881c805b11d4025861903e100ae0d982fb0341009e40e85951065002628f8c270a6d001e023801b0081001601a836e8003209c0048005096a0004015800b062a0c0c1858311004e148c159803b006e0aa424c8511070e0e0448689d31482259c01682a314160954003824910c100de0158001000a00241c3803d006e246201ec2a9091e0e1c01e8037122900f624e83870076009c291800b06220c0c159847309ee132c01b88fd054623c4139863f0c7a179c324871103c2330c4768217120a0ea428c806c807700dc01d4027870e009c01bc48b005b0fa431481eb01ce04f42844027923a0e0401b890c80130014000802b00160c5418b830306220024413802d0076009c1c388fd123a0e044868493045200f405a82b111ea2454476823f054208943f2403b870e2422016c3871201009e00583110606148c159830b070e23f4151802d190e0b4c47c82c110050026004802b0a3200040058005005600244138027009a014c185830306ae13d4028803b008a0d444e589e9130e11dc25087d30c0900ee005831106060ac4185880d100a0b542aa803a80a30c0c000830b06ae0014015881d057a0c0c2188bf300160c44158830b06ae0114170874f0b3e074c3a14045940e0e04040803519020f3c047402786160c0c1ab831506220b4c0d8804500aa281c4f589ab0702014402b8a230d3e1444031805f02fa009c1288a2d0f260a7a02ac05506a2018e005831506060c2c288825104720d943f380e3004d01564f482c11351011640687ab038e070c409801f87a21aca004c0010056)) (q (ReplayFast.packedGroup 6 0x61436e80870da5022e02f86e500be074c04f4067802201c40338097186e017c07d40678e02023404b805f197e074c0c2806703a21b8c361808b0d99025e02f8cbf013d017e1a68c3700be21141dc805f012e029c61b81d30e02228c433833b0266229404e889c814f00440388c370ef9025e02f8c37114d017e02f80970166074c00880710b121da204bc3b900be025c22580f9066e0044053818503a61c0406c82050cea160429c86c701bd03662c48878814f017c0088071014d025e02f80970b12216a04bc01100be036406e8235012e027446440dd8022017c0e980d980e216243d0405f802201c402f876b03a632fc426405f81ba0abc33a8573002201c402f8243011a0a3419a831f05f203640c280f3013a1e1a079c01100e2017c19a8243011a0a3406e82af0cea15cc17c8185063e03641dc8cbf03d1037642e801100e2017c06e8097013a074c46440978486023418f828d066a0ee40e98cbf087a061445988c7012e134411382470bf610ac1d140dd80e21e9a02fc701107a1c041dc813f0ee608d415780f903a60c7c380828d0cee180c33a85d90a7a0cdc1dc81af197e0474435805f0592025c03c82df01b902ce42c83e11099021618d808480bf104443440118e02004402f80f3064e02ca079c0ff01e6076c45c40ff81e6004437940f3881a03c62c4882e8023004402f40df917e018e06f88d680bf0d3402f80f103a6018c65f85891169018e07881d300be03cc65f8185008a2204380834910da2264031861a81e732fc45d40f180be1e6c2c4879701e232fc3c140f1808a1dd43b3831f0e020d243b8877b01b30974042c2e10489017e04280d903a632fc02f40df90f2216419d809d0266238202fc045081a037c2b980f10e0206cc2c48349065e22bc424886f00be226a078c08d0b56220a06fc40d0b12230206cc40d014f16243ab408587721d6c0e880a703a602142cd86e4810b021437240a78eb607440c283b9014e0f8437a8701011a036437d86d3186e021c36e40a783a604b2042c701010901d603a877c813f053c34b4087840a186a031c847040a2262022c0450456018c38980450532043a022c29901f2011203ac79f055e1e9a022c075008a1bbc053809f020a0cac17a808709c1011603180450fc61f3a03ac04500c601d40af86a880eb0a6407c406780ce1a640e986e680cf07440ed8788808b0a6402280750e020a6402280750646019c179827c80cf011403181d8808b0a6407c80ff198e018c14c87b70fae011438280f101e604843e087df066a04ac0f6404581fe331c03187d705e20c8c14c86a90256037c3f087df022e019c0798341008a1a3c186860c81ff0a6407c812b00c60a640f08705013a043407987b70fbe1f840f2833b026608841e587d681f31c0404640d98ed607443654063838e0704031873101b2044403181c71172036403180ff01f2071c42840ff838e071437240d98fba018e0e081c505320c8c179806300ea09f4343406381fe0bcc0d28299020a046c38280d900c6104411040d18802034208dc1c50d7903fe19181a505320bcc07f807504fa046a07fc1bb021a1e6414c81e70e0a1034031408780de15242974045820a0cac0c48291068e021c02240d185ea04140688cc70d8a005411f8147027903c617480f081f7074436e4087842a021a07bc2690fe101d6031808d00ea06ec1158707080204440a640e184561a1a03ac22b0e25018e0318195011a1f6c0e081bb038a1bd403a873701f61e7a03ac7db038206ec0e286f50e6e1e7c178832300ea0c1434740758dde029c04f810505e20c8c0704063832a042404681b100c603dc04e815680c703dc178832300c6055c03a828106ae0c1403d80f701fe06ec0d1879880eb03dc178815701fe018c0dd87a301ee0bc40ab80ff00c606ec03a876b01ee03fc0dd821d067204cc3d34063864603dc178815700c60a041ab830500f607ba031c0f700ea1edc0d583350676018c3e141ab83561f7c0f6c1330fc106c60ca81b101ee07140dd81ed0f2a0bc407f86f083db331c40841e7838a06ec34b417783ce237a07fc0ff020a1bbc04f80a703da02c403781768363023407b87d7036207be1bb822103cb105c3ec41e183c21aa20ecc2170e25065604681d9011a06540e380f70fc603e434d4195832a1f3a0ecc7db038e22fa0cac0f70376071437280f90f0d042643180f381e6023408487b9037607143b986d307fa03e443a40df86460bd408280df01a20c1427840f185220cac08286ef01e20652090c28317f20c1417883230d1d038609080e10d1e05dc02d854882131ee40e3887281e71c9410d808d8212023465f8872811b32fc0468109110902361a68109021e03cc65f82f50b120764460808d021a103445d41d9878a114c2d283c50b120bd40ec808d077207bc1e281e483df0cec0f7840d116e22b4099884683df0cec45e88af026621220f4c33b0f0a1d843c0858f0267098412640f3997e042408780f3021204b60e886e481e732fc3c380f30bbe0bd434a410f825a04cc115810e8267042465f8731197e08b2096c109039a32fc398410983de07a408481d30eee00460d981af05f604b409981ed0022080c33240f581ea028e05c80fd014507a608481e8849b112c27384d10ca107a6115872883b304341948250821309340f7810903a6) (q (ReplayFast.packedGroup 6 0x643c781cf0dd9015602a872281bf2bfc01e4079837e072c344404580f2011206ec1bf1039036641987f3105502fe05f80ea81a3129464f40c582ba054c58040c1951e052c54a40bf91b600fc39540bb83aa07243c340b988820772059c1d50e45027e1f2809e8023004403840ab8b221e9a054c2fb0b8102960aa816902d62a42051c441004d00561e18014808708bc021408d822e1f5a039c08d023e01ca03fc1cf00fd01961f38065182a0262050c57d094602842a0846308ba208c10440a18946198c2e5864b0c8232ac104409f87021f543094011802213ba04ec01108f90266008841e812f0044211409580221092046c0110e41022e3558749039e1f4200bc44317fe005a043c3b50b5901fe008875880cf00441e1883080bf06e43ad402b80221bdc00bc009076a019a004c06708860024033803d00be08f401583bb025e088423488b111722134462801706c609b403f40678056011202fc01301e100ae009882f007a00ac22184570b3e0ed41dd858900be04bc11081c300ce11a43eb87d90fbe045c1b1807f85162e92004c013105e06242ce819f087e0c0c004402b802620bc2c4802a80f70ea41b540798022151a039c0110f5d01b61bb807e807b004c417802706f60e9200ac011119d004e0098019068206cc0098015003202940684019802a174c00c40158026009c2dc8015007a004c039870100d901ce00a86d880db070c3df403d910a005601380130b72009c2c280270b1a005409480130e02207401e806d0dba048c35440618776009a00ac027002a161201ec6fb03861f8200bc8c5109a13444584015804e1634177801307760ed40008017002a041c08581810d8a304a00ac013004e0bbc00b83b5077600f400a40178cda2b0c299810301fa005a00ac0270886004c10982ef068e10040c480150d8a304c0c0819702720f7201ec34703120cb410683a5063207fc0624017802e0bf426c40198022004c02286f703861c2a009c0270ba6006443180270e0600f401381290886174c00c806108ae026400988970cae21042c688950472093a030c03d004e174c00c87bf0386221201ec0270ba6006436c402b80221d3200cc061003200ac61b8cbf0886115c09480990026219c439858d10fe0464042402b802221ec00cc07300c2009c61b8cbf0886115c09480990b1a0064009802b04c600f42278085114a211410388a2807b239442e88a711b20254170803c80332324462844f0352006401588b08033087c00c884c807b134401e406986fe01a2039c6d300e2110c04c807300e2110c0308c3708ae04a436e81510b1a021437d407380c232fc372407180221bda037c0111025018603086bd00db070c3d8406180c2018e381802680c301841da804480c3018400883c11185018602287cf0dca21cc45888c50182099c030810b08d20a1c42684d115e1018645c83bb081e22aa022c0111185009e4188011804e01b400881db101200440ed8027008a074c34b80630022076c013804502c90046008806100de32fc00881cd00c21cc2037c1910b050186008802703a2011435e401180c21d6c00881d70e45004606580270022042c0ab8063038a213a030c02700c21a5c3c3804500dd0186038806101c201841fe815704a901c6013806d0dc9019e134826f0f69018e013801900210186036802780c2009c0f94019814602e40d98305065a066c00c8bf2804f0184119802703ae1c8c031814502fa009a031c067004f009c35e406180c20d340318071022a0682038c0270cf9018e013867d022a069a030c0bb08a60184013c02700c622a2013ccbf004d01be3ad81bb039a082a031c063078a07cc08a8027878a009a036c04500c7018c391404587720efc02281bb002201e414083250dd208840f2807905ee0044140832506ae0c1c0368201060a01ec038806f02020fec298807301c608da038c07900220a0419286e900da0bdc0bf878d027601c203cc045037601e40228589077e074c45f8411115501e603c87ce80f70ca403d407983a601161e2804500220a043ad8c45015603a2022c81d008a071c3d84045802203d43a98011077e090412d858906920d3407a804500f21e943ce8085114901e6008804501ea02a43ab84110ef21e443b68265010901b6050820e80c705241154029805202fa022c0a90119004600881bb010d0046045801107fa1d6a008c01110ae004420b8853081a0ddc42c401180221af40e280868023022c04e804511ba00440458097022a011417b8c05064e09f404f80d911bd0116419840d012e022c17b80b300f23014193827d022a01140368187089a037419e806304920c7c3ff819902660a344514063812e022c60280b3081a0c9c17b827d00c60376045811506ee238a036c08b012e301408a832705ee09f4008809e808b0044022806d0212027c22684d306ee224a059c01101662374008808b012e0454602832705ee09f4059809f02ee036619e88d5026621da059c4170441027e3eb87e10896027a053c2f702fd027e3f087df02821ee204bc811010d022e045881c80bf041c1eb805f0bf9022e0e3808780221ec2038c4110fb500461a6801101e1017e08384470cc20fdc29888388023017c038801080bf017c033c1d10eb5017e033805f0d95019e02f806701161afc1a1805f17ca09fc04681350d16) (ReplayFast.packedGroup 6 0x264034401b81de006a02cc0c3174601f4553404384ca1aba00dc067003607ac16d8031804e020a00dc0cb00ce006c071858d0002010c02c8469006207ac0354059803607ac06580430b1a00040c58072808705fc052401b83d601642c6800101c6019c0658469008601b40d7806f105e042c009801a80df032c071858d00020dec0c680d5021501b60b8806b80e603843914043899e015446880730316063c0c4801d00f202c4072804280b315840f580db15d2123c05f88d100a900ce06e808c806300f4085402f81e6022c0e181b70f11009e02b8091022e037c033814900da01dc0178033006204dc0bd805900d62c440138015162501ae078840100d612d4204809f15ba064c086810480d710240358027177501ae0358027880e009a035c0f100dd016606f806d006205ec09b802f01e201dc05780330122045c0338149080e18a4204802700d6046402c806f87ca01bc086c0e30add01660788119021a03c45e7811500b22e12086c2bf069e043208cc11b002a2c6408c8b0882372c74585811985861acc3d581b70ea101ae078811b00d62c1400a8b0680d704640c9806a82372b5c00a8ad482332d2c04e8b4c80d701ac02c8b6680d700541f28b6d05861dea02cc2c30ea1009e25580fb009201ac2648107004e038c180805909d60a2a036c06700d9045e03380a307ae015c0a18ca48123019c0484111820e09da087c6f911ee206a079c0f30d550426033828a820f121c0fa856a80bf2bbc00a8aec8057207402f87b0804f00ac01340fd8212009a002c005004d02fe05f8026817302e40134087810e009a00bc017004d03de2e9802681eb194c01340f18cda009a077c59f004d03ae2cb802681c7168c01340cd88ae009a065c455004d032622180268187031400a8aa4814b029439140b78c5a0034657400b80161be2059c0b7022102be03382ef04920dec33381ac8133031403e8bd080f301e43914097820220ba04ac585004d02260ea881c81030554391407f977a01f45584073983e2342038c2fb172501be07a810e808b01f4543402b8b1a11540774021801a0df200fc01f156e005455e401f80fa03145e6401b82021c8a008c01b0e46096c008801f0056083404081bd004100461e0801b0196096c0088045024a1c32010c1e30f59006e0138021002e00b41e0801a80d32afc00a8aba80bb18a41294013802620ba005c0f10386002a02dc0cb01d6043a016c02d00930f04013402d80421c04015c0cb033a040a010c50b004d007e00f826d04de1f9a00fc0f71035006e08380e304de002e0e78744800f016c591800b16a2001c15e82c10c522d22003c0b3152e002c5a8800716aa031402d8b230092056400d80690b7a170c30b86091822327406482e3012e2d2414c861507560eec1df8073005601fc038401b81662a5c0038b55018a00840164007871e02cc54b805b1646001c5ae800b16a20b1403e8b5304ea2b4c57580cd00360b6421b801f00dd006e1f48c6318660ed408b400780b62c8c00380b3152e05641c5811916a5001e0598a9702b201f45a9827516b22b4c57588eb003602240668007169216f412580c2801702cc54b800b018a2d542ae805b164632cc5ae80b3152e002c0628b55095601ac2b1856516b22d5c5ad8b5f0946132c23c851b0afa14fa005c05b164602cc54b8159012a02cc54b800b1606016c591815916aa0274016c38916a5002e0598a9700b62c8c0ac800b16aa03141c48b53005a2d2402e84b303061c8a005c0b3152e002c4e4809900fa2d4c01fc489007e0fc41b9409981662a5c02d8b2302b202561c58b53012a02ba02dc0b3152e016c5a9807d02360e3c5aa405b82362d540598a9700162724244811f016a016c5698aeb01fa308c5818401080e058c1af80071866170c1ef8c110131047e08d838b16a9046e08f8b530242162c61f8643160617140598a9702362d440b681f1008e2baa08dc0b302362a5a090c49d16b1047e0598a970712031208dc17102d21c8a059c3910016272401383b5078200145a9801516aa12ac26489c9004e002c1da800516a600545aa8a63017212142438b5716b60f8c059802f15a60e8446a40b3804e0f0c0b04005806a0dc40028467016504662ab8b5b012b0f8c21986710129045e1dc807081bf0bdc06f41098262115a07ac0eb01ea1a9a075c1b7021102de05b81cf01d5045658b819315c1044607581c30e7d043e3c1874103861a4a082c7390d16070c3a940df80ce041406f810b8216043608681070c9904363a381cf0d51042e37280e3820e038c39d4109839e1f22083c1c3036e1e1a071c1cf0f9d037e01381750cda00bc07180df078e0582071c17501c619b206fc02702ea19b401780df0d8a3292082c173035d040e40d86b504ce1fda04bc37f012d02561bf8094802b0e0400a4101882a005207fc40f002903161c3801481830314060400981960022015c34f005503860a480e081a3013c06840178196005a07ec03f06e203ee1da80268083010401340f980ce0a2207ac69303721b82079c69903721b9a078c785036e1f32075c7c7036e1e02046c08d0fbd03a60bf872281c306240c580798dfa01e435181b50d1901560bc80548167015c05c837c80330d8c00ac015197e088200ac8ab002a088400c85890165006600c80b381661bb200cc34f105e)))) (q (q (ReplayFast.packedGroup 5 0x140aa8027001a00546114027800a00d40aa802700fa00540248005105e100c0fb8acc806b03ec657402780920014013882f080607dc5ef4027800a2aec0ac801580ee1c8a002c0fb00c2009c59d89c1138600540628b37000a2a52013c0350736014c013403580c22a544e089c300fa2cdc61980b9016d009e03380831382270c54a807d018a2cdc59d803f01821c8a00cc2110475003e07d801900ce012425a80c51556009c00786f8804f13f427b8aad00362aa2007c04b002e00644818059120a00a40248067150a3064013801b019e002c53e81b300e2003a013c01915562a1402485710ace0bbc475805d1542092c3fe401980c203ec06f801900a200d200cc02700a60b6c24d83e918be20bc0288149007205cc035804f00be00f400a8018809f2e8c5d78aef17662dec5cd8bad0586013c12581fd0bd617b4325805680d701240f5405788f6132c31c853b09e500665d18b79174e2ea406882c30c2e006431e8bab0136006c5d2405385ce009c417405182de00e201ecb9917360274586403980ce06bc025803d06ee019c02b80df007100f6009810a8013012c024810b01ee002401e8050806f00dc025c06100d6014c0258a6280d7014c02580df18be0432029c06100a60bdc0868c8702fd014e1c784ab00962344053404b8092012c03080e305ee0442025c02705ee05fc204810c808f018407d804a808b019c35e403580ce060401a857e804b06f40e48746803f0a2c06380f8803313f40504003800600641b0801e803312ac0128019008e24540398045152615940bf8080808f0114001801909560d84012858d0aca000403f807302ce03a2022c0cd0033019c00180fb0146011400c80d302b500660518067000603ec0ad80cb0006011406484ab0092019c07d80d700a62aa4026800f0c5a08c400c8cbf05da13240fc810702620bdc09340198146032405d87230b1202cc00c805a800703ec0018047149628f424483b6808f01ac001802500de00a403683790172011c619805500e6032c2b3406d804a00a460c83e901ce02dc1f8806c808f00940148c19017201ec2d68c3315c62c6c5b58afb17c62ce40768163008e0a9c307406f80de01aa03bc17f0aba159407e406f95ee019c06986bc80db2dac57d8be1171a2f8c58d80d10c6e02f2035c003004a2adc55e8915091203ec1b68371014600341384003804a031455b891500062b0407d8029984e044a001c915004a00a40018c87152603ec60c8a9b00aa039c1f8882f151a0404049405581f6321c05c85ad00a900a628d80fb122a009460c8a9b00d60f7c01483f1151901ae60c8a9b0b5a2a341f3802880d3) (ReplayFast.packedGroup 4 0xc0400f801901b20072000c0a3009210e42ba803b0001001e03380fb01ce0864025804907d20fac1f6800700ba042400f80a9053a07ac0104007809603e40038011001e07ea003c067009603e40048007001e1ac458782a71761002603386f90086040a002c003012e1c8a001c0670062001401180fb0b12006c00480028047019c002803100ce032c2c6800101de038c07d837b00361c8c0c6800301c2307c0d7807901aa00ca002c005002b32fc025872300c600940224005801a019c02480fb0062010400a80230002001411180350051008e02080490075005601d8068801b00340248565009600542ae85870075002e033804b0092002c01b802e802b019c00680df0092159400280fb03be000c25588d10b120022006c565008a003439180cd019202ea006c565008a025465f80250e45001603380050072020a002c015001a0014011803500d2000407d8027005230641f8803d018a2a7c5658093151d00f65f38b6f01262c7a01ac923018a2952013c0fb00aa039a011c015001a01a40028035080620bc631802301b601ec001802701f6044a013c035080601a40438026806b2b340628be8804f009c0628acb153e2a3c0568064804f2f9c5b78ae5163e08940324015801a01a40008005018208a40808159105e248c02a8566801b)) (q (ReplayFast.packedGroup 3 0x1df43cc86770a7a02141ea85b70eee0bd4002811d0809001e003800f802a2072003c0450092001c0e781c303aa1c8c007826f005a1d12007c06101ea001c00780450386073c3a3804503aa1c8c2c4882f186e073c3be80850eee011c07f8798801f23fc0224007808a001c391801501120112006c04909910026075838c800f012c00b4005807205fa001c78701561e8a000c00500ce000c06f82ef0026012c024800d01f60004026837d08ce02d4003400180ce000c06f82f505de004c0258049001a0004003c00701f21c0401540078096012402e805900220022000c06701f6012c02483e90432039c00380010612) (q (ReplayFast.packedGroup 2 0x2e0058015011d000e003834d002a163404a80110092000a008c1cf0089001e00a8011000e019c02480c9021d0046022800701460324008881d039e1e9c022834d0082016c03080ff105d00460228007019220740e781c30e8e011440e81d50e4609bc0e78589105e113c61b85890af6001c05180c900ea) (ReplayFast.packedGroup 1 0x1e001c2c68003012a16340058009000a0184000800d0add00160308c8700090036083800c800b000400a8005011d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18531 : (runProg 6 (evenMask 217) (s18531,get4 s18531 0) p18531).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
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
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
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
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h44 h62 h80 h84 h99 h103 h104 h108 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u101 := (R u104 (R u103 (R u99 Z2004 99) 103) 104)
  have u111 := (R u104 (R u103 (R u99 Z2008 99) 103) 104)
  have u119 := (R u104 (R u103 (R u99 Z2009 99) 103) 104)
  have u71 := (R u104 (R u103 (R u99 Z2010 99) 103) 104)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4305 u20 20) u62 62) u84 84) u126 126)
  have u81 := (R (R (R (R Z4306 u20 20) u62 62) u84 84) u126 126)
  have u33 := (R (R (R (R Z4307 u20 20) u62 62) u84 84) u126 126)
  have u97 := (R (R (R (R Z4308 u20 20) u62 62) u84 84) u126 126)
  have good : Claims4 f s18531 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5339 u20 20) u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z980,Z6444,Z980,Z980⟩,Z2189,Z3574⟩,⟨⟨(R Z191 u84 84),Z5601,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1241,Z6726,Z1241,Z1241⟩,(R u49 Z2531 49),(R (R Z4735 u20 20) u84 84)⟩,⟨⟨Z489,Z5980,Z489,Z489⟩,⟨(R u93 Z1487 93),Z7187,(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2849,Z4910⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z6182,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u44 Z1832 44),Z7577,(R u44 Z1832 44),(R u44 Z1832 44)⟩,Z3234,Z5139⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5376 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1109,Z6494,Z1109,Z1109⟩,(R (R u44 Z2266 44) u60 60),Z3639⟩,⟨⟨Z276,(R (R Z5670 u62 62) u126 126),Z276,Z276⟩,⟨Z1321,Z6806,Z1321,Z1321⟩,(R u49 Z2579 49),Z4772⟩,⟨⟨Z524,Z6024,Z524,Z524⟩,⟨(R u29 Z1508 29),Z7285,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2933 113),(R (R Z4947 u20 20) u84 84)⟩,⟨⟨(R Z721 u80 80),Z6238,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1943,Z7642,Z1943,Z1943⟩,(R u124 Z3308 124),Z5182⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5441 u62 62) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1147,(R Z6556 u119 119),Z1147,Z1147⟩,(R u109 Z2356 109),Z3797⟩,⟨⟨Z308,Z5742,Z308,Z308⟩,⟨Z1368,Z6875,Z1368,Z1368⟩,(R (R Z2654 u20 20) u60 60),Z4799⟩,⟨⟨Z556,Z6064,Z556,Z556⟩,⟨(R u93 Z1581 93),Z7390,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R Z3021 u60 60),Z5066⟩,⟨⟨(R u16 Z784 16),Z6290,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u104 (R u103 Z2064 103) 104),Z7696,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,Z3353,(R (R Z5256 u62 62) u126 126)⟩⟩,⟨⟨⟨Z150,Z5517,Z150,Z150⟩,⟨Z1205,Z6681,Z1205,Z1205⟩,(R u49 Z2496 49),Z3852⟩,⟨⟨Z391,(R (R Z5858 u62 62) u126 126),Z391,Z391⟩,⟨Z1414,Z6995,Z1414,Z1414⟩,(R Z2785 u126 126),Z4852⟩,⟨⟨Z579,(R Z6122 u71 71),Z579,Z579⟩,⟨Z1712,Z7521,Z1712,Z1712⟩,(R u124 Z3091 124),Z5091⟩,⟨⟨(R (R Z905 u17 17) u20 20),Z6392,(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R u44 Z2138 44),(R Z7833 u119 119),(R u44 Z2138 44),(R u44 Z2138 44)⟩,Z3491,(R (R Z5312 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5347 u20 20) u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z988 u81 81),Z6454,(R Z988 u81 81),(R Z988 u81 81)⟩,(R u99 Z2235 99),Z3585⟩,⟨⟨(R u1 Z195 1),Z5618,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1252 u84 84),(R Z6747 u71 71),(R Z1252 u84 84),(R Z1252 u84 84)⟩,(R u113 Z2551 113),Z4751⟩,⟨⟨Z499,Z5988,Z499,Z499⟩,⟨(R u93 Z1491 93),Z7217,(R u93 Z1491 93),(R u93 Z1491 93)⟩,Z2858,(R (R Z4921 u20 20) u84 84)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6192,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u104 (R u99 Z1845 99) 104),(R Z7593 u119 119),(R u104 (R u99 Z1845 99) 104),(R u104 (R u99 Z1845 99) 104)⟩,(R Z3260 u111 111),Z5147⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5381 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1124,Z6514,Z1124,Z1124⟩,(R u45 Z2303 45),Z3719⟩,⟨⟨Z285,Z5710,Z285,Z285⟩,⟨Z1347,Z6824,Z1347,Z1347⟩,(R u113 Z2603 113),(R (R Z4782 u62 62) u126 126)⟩,⟨⟨Z536,Z6034,Z536,Z536⟩,⟨(R u93 Z1531 93),Z7333,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R Z2970 u60 60),(R (R Z4989 u62 62) u126 126)⟩,⟨⟨(R u16 Z733 16),Z6248,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u104 Z1963 104),Z7650,(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z3318,(R (R Z5193 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5458,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1158,Z6654,Z1158,Z1158⟩,(R u109 Z2364 109),Z3818⟩,⟨⟨(R Z325 u39 39),(R (R Z5752 u62 62) u126 126),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1383,(R Z6880 u119 119),Z1383,Z1383⟩,(R Z2677 u84 84),Z4809⟩,⟨⟨Z565,Z6084,Z565,Z565⟩,⟨(R u93 Z1591 93),Z7489,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u124 Z3030 124),Z5072⟩,⟨⟨(R u16 Z788 16),Z6354,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u104 Z2068 104),(R Z7729 u119 119),(R u104 Z2068 104),(R u104 Z2068 104)⟩,Z3372,Z5261⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5532,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1215,Z6688,Z1215,Z1215⟩,(R u113 Z2507 113),Z3861⟩,⟨⟨(R (R Z400 u71 71) u80 80),Z5935,(R (R Z400 u71 71) u80 80),(R (R Z400 u71 71) u80 80)⟩,⟨Z1442,Z7029,Z1442,Z1442⟩,Z2802,Z4859⟩,⟨⟨(R u44 (R u16 Z583 16) 44),(R Z6146 u71 71),(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨(R Z1736 u33 33),Z7530,(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u124 Z3100 124),Z5096⟩,⟨⟨Z926,Z6404,Z926,Z926⟩,⟨Z2156,Z7842,Z2156,Z2156⟩,Z3498,(R (R Z5317 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5357 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1077 93),Z6474,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u44 Z2247 44),Z3596⟩,⟨⟨Z257,Z5637,Z257,Z257⟩,⟨(R u93 Z1281 93),Z6768,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u113 Z2555 113),Z4759⟩,⟨⟨Z504,Z6008,Z504,Z504⟩,⟨(R u93 Z1495 93),Z7238,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u104 Z2880 104),Z4932⟩,⟨⟨Z671,Z6212,Z671,Z671⟩,⟨(R u104 (R u99 Z1851 99) 104),Z7624,(R u104 (R u99 Z1851 99) 104),(R u104 (R u99 Z1851 99) 104)⟩,Z3273,Z5156⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R (R Z5410 u20 20) u62 62) u84 84) u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1135,Z6528,Z1135,Z1135⟩,(R u109 Z2316 109),Z3741⟩,⟨⟨Z290,(R (R Z5723 u62 62) u126 126),Z290,Z290⟩,⟨Z1354,Z6834,Z1354,Z1354⟩,(R u113 Z2616 113),(R (R Z4786 u20 20) u84 84)⟩,⟨⟨Z542,Z6048,Z542,Z542⟩,⟨(R u29 Z1555 29),Z7348,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u124 Z2986 124),(R (R Z5010 u62 62) u126 126)⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z6270,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R Z1975 u101 101),Z7675,(R Z1975 u101 101),(R Z1975 u101 101)⟩,Z3323,(R (R (R (R Z5206 u20 20) u62 62) u84 84) u126 126)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5466,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1196 u119 119),Z6664,(R Z1196 u119 119),(R Z1196 u119 119)⟩,(R u45 Z2398 45),Z3826⟩,⟨⟨Z356,(R (R Z5784 u62 62) u126 126),Z356,Z356⟩,⟨Z1406,Z6911,Z1406,Z1406⟩,Z2750,Z4822⟩,⟨⟨(R u44 Z569 44),Z6096,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u16 Z1623 16),Z7501,(R u16 Z1623 16),(R u16 Z1623 16)⟩,(R u124 Z3035 124),(R (R Z5076 u20 20) u84 84)⟩,⟨⟨(R u16 Z792 16),Z6362,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u104 Z2076 104),Z7758,(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z3385,Z5267⟩⟩,⟨⟨⟨Z176,Z5538,Z176,Z176⟩,⟨(R Z1222 u20 20),(R Z6696 u119 119),(R Z1222 u20 20),(R Z1222 u20 20)⟩,(R u49 Z2523 49),Z3880⟩,⟨⟨(R u65 Z434 65),(R Z5960 u71 71),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1451,(R Z7113 u71 71),Z1451,Z1451⟩,(R Z2812 u39 39),(R (R Z4874 u62 62) u126 126)⟩,⟨⟨Z594,(R (R Z6156 u71 71) u119 119),Z594,Z594⟩,⟨(R Z1761 u97 97),(R Z7557 u119 119),(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u124 (R Z3104 u108 108) 124),Z5108⟩,⟨⟨(R Z934 u81 81),Z6426,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z2180,Z7848,Z2180,Z2180⟩,Z3505,(R (R Z5323 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5368 u20 20) u84 84),Z35,Z35⟩,⟨Z1098,Z6484,Z1098,Z1098⟩,(R u44 Z2255 44),Z3620⟩,⟨⟨Z268,Z5656,Z268,Z268⟩,⟨Z1307,Z6796,Z1307,Z1307⟩,Z2574,Z4767⟩,⟨⟨Z510,(R Z6016 u119 119),Z510,Z510⟩,⟨(R u93 Z1499 93),Z7255,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u104 Z2886 104),(R (R Z4941 u20 20) u84 84)⟩,⟨⟨Z715,(R Z6220 u119 119),Z715,Z715⟩,⟨Z1860,Z7633,Z1860,Z1860⟩,(R u124 Z3297 124),(R (R Z5176 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5424,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1143,Z6548,Z1143,Z1143⟩,(R (R u109 (R Z2328 u101 101) 109) u111 111),Z3767⟩,⟨⟨Z296,(R (R Z5736 u62 62) u126 126),Z296,Z296⟩,⟨Z1358,Z6845,Z1358,Z1358⟩,(R (R Z2650 u20 20) u60 60),(R (R Z4794 u20 20) u84 84)⟩,⟨⟨Z546,Z6056,Z546,Z546⟩,⟨(R u29 Z1567 29),Z7383,(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2999,(R (R Z5057 u20 20) u84 84)⟩,⟨⟨(R u16 Z780 16),(R Z6280 u119 119),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u104 (R u103 Z2060 103) 104),Z7686,(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,Z3335,(R (R Z5233 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5497 u62 62) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1200 u71 71) u119 119),(R Z6674 u119 119),(R (R Z1200 u71 71) u119 119),(R (R Z1200 u71 71) u119 119)⟩,(R u49 Z2490 49),Z3842⟩,⟨⟨(R u16 Z364 16),(R (R Z5816 u62 62) u126 126),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1410,Z6976,Z1410,Z1410⟩,Z2773,(R (R Z4836 u62 62) u126 126)⟩,⟨⟨(R u44 Z574 44),(R Z6114 u71 71),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1654,(R Z7508 u119 119),Z1654,Z1654⟩,(R u124 Z3083 124),(R (R Z5083 u20 20) u84 84)⟩,⟨⟨(R u16 Z796 16),Z6382,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u109 Z2116 109),(R Z7763 u119 119),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3452,(R (R Z5296 u62 62) u126 126)⟩⟩,⟨⟨⟨Z185,(R (R Z5575 u62 62) u126 126),Z185,Z185⟩,⟨Z1229,Z6708,Z1229,Z1229⟩,(R u49 Z2527 49),Z3884⟩,⟨⟨Z481,Z5968,Z481,Z481⟩,⟨(R u29 Z1483 29),(R Z7136 u71 71),(R u29 Z1483 29),(R u29 Z1483 29)⟩,Z2842,(R (R Z4899 u62 62) u126 126)⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z6170,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u103 (R u99 Z1808 99) 103),Z7568,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,(R u109 (R u93 Z3151 93) 109),Z5128⟩,⟨⟨(R (R Z959 u17 17) u20 20),(R Z6434 u119 119),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,(R Z2185 u108 108),Z3531,(R (R Z5330 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5340 u20 20) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z983 u81 81) u84 84),Z6448,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,(R u44 Z2199 44),Z3575⟩,⟨⟨(R Z192 u84 84),Z5602,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1247,Z6730,Z1247,Z1247⟩,(R u49 Z2532 49),Z4738⟩,⟨⟨Z496,Z5982,Z496,Z496⟩,⟨(R u93 Z1488 93),Z7203,(R u93 Z1488 93),(R u93 Z1488 93)⟩,Z2851,Z4911⟩,⟨⟨Z618,Z6184,Z618,Z618⟩,⟨(R u44 Z1833 44),Z7587,(R u44 Z1833 44),(R u44 Z1833 44)⟩,Z3235,Z5141⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5377 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1111,Z6496,Z1111,Z1111⟩,(R (R u44 Z2267 44) u60 60),Z3641⟩,⟨⟨Z281,(R (R Z5678 u62 62) u126 126),Z281,Z281⟩,⟨Z1322,Z6817,Z1322,Z1322⟩,(R u49 Z2586 49),Z4773⟩,⟨⟨Z531,Z6026,Z531,Z531⟩,⟨(R u93 Z1527 93),Z7308,(R u93 Z1527 93),(R u93 Z1527 93)⟩,Z2946,(R (R (R (R Z4950 u20 20) u62 62) u84 84) u126 126)⟩,⟨⟨Z722,Z6240,Z722,Z722⟩,⟨(R Z1948 u40 40),Z7646,(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u124 Z3309 124),(R (R Z5188 u62 62) u126 126)⟩⟩,⟨⟨⟨Z87,Z5450,Z87,Z87⟩,⟨Z1148,Z6560,Z1148,Z1148⟩,(R u109 Z2359 109),Z3799⟩,⟨⟨Z321,(R (R Z5745 u62 62) u126 126),Z321,Z321⟩,⟨Z1369,Z6876,Z1369,Z1369⟩,(R u124 Z2659 124),Z4802⟩,⟨⟨Z559,Z6078,Z559,Z559⟩,⟨(R u93 Z1582 93),Z7391,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R Z3023 u60 60),Z5068⟩,⟨⟨(R u16 Z785 16),Z6292,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u104 (R u103 Z2065 103) 104),(R Z7723 u119 119),(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,Z3355,Z5257⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5519 u62 62) u126 126),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1209,Z6682,Z1209,Z1209⟩,(R u49 Z2499 49),Z3853⟩,⟨⟨(R u104 Z392 104),(R (R Z5862 u62 62) u126 126),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R (R Z1437 u20 20) u60 60),Z7022,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,(R Z2786 u126 126),Z4855⟩,⟨⟨(R u44 Z580 44),(R Z6128 u71 71),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1723,Z7526,Z1723,Z1723⟩,(R u124 Z3093 124),Z5092⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z6396,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R u44 Z2150 44),Z7834,(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3493,(R (R Z5313 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R (R Z5350 u20 20) u62 62) u84 84) u126 126),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u29 Z1044 29),Z6456,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R (R Z2238 u108 108) u111 111),Z3589⟩,⟨⟨(R u1 Z206 1),(R (R Z5623 u62 62) u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1253 u84 84),Z6748,(R Z1253 u84 84),(R Z1253 u84 84)⟩,(R u113 Z2552 113),(R (R Z4752 u20 20) u84 84)⟩,⟨⟨Z500,Z5990,Z500,Z500⟩,⟨(R u93 Z1492 93),Z7221,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R Z2864 u40 40),Z4922⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6194,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u99 Z1847 99),Z7596,(R u99 Z1847 99),(R u99 Z1847 99)⟩,(R (R Z3261 u111 111) u119 119),Z5150⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z5388 u20 20) u62 62) u84 84) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1132,Z6516,Z1132,Z1132⟩,(R u45 Z2309 45),Z3726⟩,⟨⟨Z287,(R (R Z5715 u62 62) u126 126),Z287,Z287⟩,⟨Z1348,(R Z6825 u119 119),Z1348,Z1348⟩,(R u113 (R u99 Z2604 99) 113),Z4783⟩,⟨⟨Z537,Z6036,Z537,Z537⟩,⟨(R u93 Z1532 93),Z7338,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R Z2971 u62 62),Z5002⟩,⟨⟨Z741,Z6252,Z741,Z741⟩,⟨(R u104 Z1966 104),Z7651,(R u104 Z1966 104),(R u104 Z1966 104)⟩,Z3319,(R (R Z5196 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5460,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1167,Z6656,Z1167,Z1167⟩,(R u45 Z2385 45),Z3821⟩,⟨⟨Z353,(R (R Z5759 u62 62) u126 126),Z353,Z353⟩,⟨Z1394,Z6882,Z1394,Z1394⟩,(R u49 Z2682 49),(R (R Z4811 u62 62) u126 126)⟩,⟨⟨(R u16 Z566 16),(R Z6086 u119 119),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1593 93),Z7491,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u124 Z3031 124),(R (R Z5073 u20 20) u84 84)⟩,⟨⟨(R u16 Z789 16),Z6356,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u104 Z2069 104),Z7731,(R u104 Z2069 104),(R u104 Z2069 104)⟩,Z3373,Z5263⟩⟩,⟨⟨⟨(R Z166 u20 20),Z5533,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1216,(R Z6690 u119 119),Z1216,Z1216⟩,(R u113 Z2511 113),Z3866⟩,⟨⟨Z406,Z5954,Z406,Z406⟩,⟨(R u124 Z1443 124),(R Z7083 u71 71),(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R Z2808 u39 39),Z4864⟩,⟨⟨(R u44 (R u16 Z584 16) 44),(R Z6148 u71 71),(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨(R Z1737 u33 33),Z7552,(R Z1737 u33 33),(R Z1737 u33 33)⟩,(R u124 (R Z3101 u108 108) 124),(R (R Z5100 u62 62) u126 126)⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z6408,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z2170,(R Z7844 u119 119),Z2170,Z2170⟩,Z3500,(R (R Z5318 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5358 u20 20) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1082 93),Z6476,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u44 Z2249 44),Z3613⟩,⟨⟨Z261,Z5642,Z261,Z261⟩,⟨(R u93 Z1286 93),Z6774,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u113 Z2556 113),Z4761⟩,⟨⟨Z506,Z6010,Z506,Z506⟩,⟨(R u93 Z1496 93),Z7242,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u104 Z2882 104),(R (R Z4935 u62 62) u126 126)⟩,⟨⟨(R u16 Z682 16),Z6214,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u99 Z1854 99),Z7625,(R u99 Z1854 99),(R u99 Z1854 99)⟩,Z3274,Z5158⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R (R Z5413 u20 20) u62 62) u84 84) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1137,Z6530,Z1137,Z1137⟩,(R u109 Z2317 109),Z3756⟩,⟨⟨Z291,Z5724,Z291,Z291⟩,⟨Z1355,(R Z6835 u119 119),Z1355,Z1355⟩,(R u113 (R u99 Z2617 99) 113),(R (R Z4787 u20 20) u84 84)⟩,⟨⟨Z543,Z6050,Z543,Z543⟩,⟨(R u29 Z1557 29),Z7352,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u124 Z2987 124),(R (R Z5019 u62 62) u126 126)⟩,⟨⟨(R (R (R Z774 u71 71) u80 80) u111 111),Z6272,(R (R (R Z774 u71 71) u80 80) u111 111),(R (R (R Z774 u71 71) u80 80) u111 111)⟩,⟨(R u104 (R u103 Z2057 103) 104),Z7676,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,Z3324,Z5208⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5471 u62 62) u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1197 u71 71) u119 119),Z6668,(R (R Z1197 u71 71) u119 119),(R (R Z1197 u71 71) u119 119)⟩,Z2435,Z3827⟩,⟨⟨(R u16 Z358 16),(R (R Z5788 u62 62) u126 126),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1407,Z6947,Z1407,Z1407⟩,(R Z2756 u62 62),(R (R Z4824 u62 62) u126 126)⟩,⟨⟨(R u16 Z570 16),Z6100,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1628,Z7502,Z1628,Z1628⟩,Z3051,(R (R Z5077 u20 20) u84 84)⟩,⟨⟨(R u16 Z793 16),Z6364,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u104 Z2082 104),Z7760,(R u104 Z2082 104),(R u104 Z2082 104)⟩,Z3410,(R (R Z5275 u62 62) u126 126)⟩⟩,⟨⟨⟨Z178,(R (R Z5540 u62 62) u126 126),Z178,Z178⟩,⟨(R Z1224 u20 20),(R Z6698 u119 119),(R Z1224 u20 20),(R Z1224 u20 20)⟩,(R u49 Z2524 49),Z3881⟩,⟨⟨Z455,Z5962,Z455,Z455⟩,⟨(R u124 Z1452 124),(R Z7117 u71 71),(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R Z2813 u39 39),(R (R Z4887 u62 62) u126 126)⟩,⟨⟨Z599,(R Z6160 u71 71),Z599,Z599⟩,⟨(R Z1762 u97 97),Z7559,(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u45 (R u29 Z3121 29) 45),(R (R Z5113 u62 62) u126 126)⟩,⟨⟨Z936,Z6428,Z936,Z936⟩,Z2182,Z3506,(R (R (R (R Z5325 u20 20) u62 62) u84 84) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5369 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1101,Z6486,Z1101,Z1101⟩,(R u44 Z2257 44),Z3633⟩,⟨⟨Z269,Z5657,Z269,Z269⟩,⟨Z1309,Z6801,Z1309,Z1309⟩,Z2575,(R (R Z4768 u20 20) u84 84)⟩,⟨⟨Z511,Z6018,Z511,Z511⟩,⟨(R u29 Z1501 29),Z7278,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2895 49),(R (R Z4942 u20 20) u84 84)⟩,⟨⟨(R Z718 u80 80),Z6224,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u104 Z1863 104),Z7637,(R u104 Z1863 104),(R u104 Z1863 104)⟩,Z3299,Z5177⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5427,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1144,Z6550,Z1144,Z1144⟩,(R u45 Z2331 45),Z3769⟩,⟨⟨Z297,Z5737,Z297,Z297⟩,⟨Z1359,Z6847,Z1359,Z1359⟩,(R Z2651 u20 20),(R (R Z4795 u20 20) u84 84)⟩,⟨⟨Z547,Z6058,Z547,Z547⟩,⟨(R u29 Z1568 29),Z7387,(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z3011,Z5062⟩,⟨⟨(R u16 Z781 16),Z6282,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u104 (R u103 Z2061 103) 104),Z7691,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,Z3339,Z5240⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z5498,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1201,(R Z6676 u119 119),Z1201,Z1201⟩,(R u49 Z2491 49),Z3843⟩,⟨⟨Z365,(R (R Z5841 u62 62) u126 126),Z365,Z365⟩,⟨Z1411,Z6981,Z1411,Z1411⟩,(R Z2781 u126 126),Z4843⟩,⟨⟨(R u44 Z575 44),(R Z6116 u71 71),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R Z1655 u80 80),Z7509,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u124 Z3085 124),(R (R (R (R Z5086 u20 20) u62 62) u84 84) u126 126)⟩,⟨⟨(R u16 Z797 16),Z6384,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u109 Z2122 109),(R Z7765 u119 119),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3456,(R (R Z5301 u62 62) u126 126)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z5579 u62 62) u126 126),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1230,Z6712,Z1230,Z1230⟩,(R u49 Z2528 49),Z3886⟩,⟨⟨Z483,Z5974,Z483,Z483⟩,⟨(R u93 Z1484 93),(R Z7158 u71 71),(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2844,(R (R Z4903 u62 62) u126 126)⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z6172,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u103 (R u99 Z1809 99) 103),Z7572,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,Z3211,Z5131⟩,⟨⟨(R (R Z960 u17 17) u20 20),(R Z6436 u119 119),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,(R Z2186 u108 108),Z3533,(R (R Z5335 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5341 u20 20) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z985 u81 81) u84 84),Z6450,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,(R Z2215 u35 35),Z3581⟩,⟨⟨(R Z193 u84 84),(R (R Z5606 u62 62) u126 126),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R Z1250 u84 84),(R Z6736 u71 71),(R Z1250 u84 84),(R Z1250 u84 84)⟩,(R u113 Z2549 113),Z4745⟩,⟨⟨Z497,Z5984,Z497,Z497⟩,⟨(R u93 Z1489 93),Z7205,(R u93 Z1489 93),(R u93 Z1489 93)⟩,Z2853,Z4916⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6186,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1834,Z7591,Z1834,Z1834⟩,Z3237,Z5144⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5378 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1114,Z6510,Z1114,Z1114⟩,(R (R u44 Z2268 44) u60 60),Z3672⟩,⟨⟨Z282,(R (R Z5703 u62 62) u126 126),Z282,Z282⟩,⟨Z1323,Z6819,Z1323,Z1323⟩,(R u49 Z2588 49),Z4775⟩,⟨⟨Z533,Z6028,Z533,Z533⟩,⟨(R u93 Z1528 93),Z7315,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R (R Z2968 u60 60) u62 62),(R (R Z4977 u62 62) u126 126)⟩,⟨⟨Z724,Z6244,Z724,Z724⟩,⟨(R u104 Z1961 104),Z7647,(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R Z3314 u126 126),Z5189⟩⟩,⟨⟨⟨Z88,(R (R Z5452 u62 62) u126 126),Z88,Z88⟩,⟨Z1154,Z6564,Z1154,Z1154⟩,(R u109 Z2360 109),Z3813⟩,⟨⟨(R Z323 u39 39),(R (R Z5748 u62 62) u126 126),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1370,Z6877,Z1370,Z1370⟩,(R u124 Z2665 124),Z4803⟩,⟨⟨Z560,Z6080,Z560,Z560⟩,⟨(R u93 Z1583 93),(R Z7394 u119 119),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u124 Z3028 124),Z5069⟩,⟨⟨(R u16 Z786 16),Z6350,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u104 (R u103 Z2066 103) 104),Z7725,(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,Z3357,Z5258⟩⟩,⟨⟨⟨Z163,Z5528,Z163,Z163⟩,⟨Z1210,Z6683,Z1210,Z1210⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3854⟩,⟨⟨(R u104 Z395 104),(R (R Z5871 u62 62) u126 126),(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R (R Z1438 u20 20) u60 60),Z7026,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,Z2792,(R (R Z4857 u62 62) u126 126)⟩,⟨⟨(R u44 Z581 44),(R Z6130 u71 71),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R Z1734 u33 33),(R Z7527 u119 119),(R Z1734 u33 33),(R Z1734 u33 33)⟩,(R u124 Z3096 124),Z5093⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z6400,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R u44 Z2151 44),Z7835,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3495,(R (R Z5314 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5352 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1070 93),Z6470,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u44 Z2243 44),Z3591⟩,⟨⟨(R (R Z244 u71 71) u101 101),Z5634,(R (R Z244 u71 71) u101 101),(R (R Z244 u71 71) u101 101)⟩,⟨(R u29 Z1255 29),Z6759,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u113 Z2553 113),Z4757⟩,⟨⟨Z501,Z5992,Z501,Z501⟩,⟨(R u93 Z1493 93),Z7227,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u104 Z2878 104),Z4926⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6196,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u99 Z1848 99),Z7618,(R u99 Z1848 99),(R u99 Z1848 99)⟩,Z3264,Z5153⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R (R Z5401 u20 20) u62 62) u84 84) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1133,(R Z6520 u119 119),Z1133,Z1133⟩,(R u45 Z2312 45),Z3729⟩,⟨⟨Z288,Z5718,Z288,Z288⟩,⟨Z1349,Z6828,Z1349,Z1349⟩,(R u113 Z2605 113),(R (R Z4784 u20 20) u84 84)⟩,⟨⟨Z539,Z6038,Z539,Z539⟩,⟨(R u93 Z1534 93),Z7340,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R (R Z2972 u60 60) u62 62),Z5005⟩,⟨⟨Z742,Z6254,Z742,Z742⟩,⟨Z1968,Z7673,Z1968,Z1968⟩,Z3320,(R (R Z5197 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5462 u62 62) u126 126),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1179,(R Z6658 u119 119),Z1179,Z1179⟩,(R u45 Z2386 45),Z3823⟩,⟨⟨Z354,(R (R Z5772 u62 62) u126 126),Z354,Z354⟩,⟨Z1395,Z6883,Z1395,Z1395⟩,(R (R Z2731 u101 101) u119 119),Z4815⟩,⟨⟨Z567,(R Z6088 u119 119),Z567,Z567⟩,⟨(R u93 Z1595 93),Z7495,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u124 Z3033 124),(R (R Z5074 u20 20) u84 84)⟩,⟨⟨(R u16 Z790 16),Z6358,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u104 Z2071 104),Z7754,(R u104 Z2071 104),(R u104 Z2071 104)⟩,Z3375,Z5264⟩⟩,⟨⟨⟨(R Z167 u20 20),Z5535,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1217,(R Z6692 u119 119),Z1217,Z1217⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3868⟩,⟨⟨(R u1 Z408 1),Z5956,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u124 Z1446 124),(R Z7108 u71 71),(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R Z2810 u39 39),(R (R Z4866 u62 62) u126 126)⟩,⟨⟨(R u44 Z585 44),(R Z6150 u71 71),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R Z1759 u97 97),Z7555,(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u124 (R Z3102 u108 108) 124),Z5105⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z6410,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z2171,Z7846,Z2171,Z2171⟩,Z3501,(R (R Z5320 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z5361 u20 20) u62 62) u84 84) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1083 93),(R Z6478 u119 119),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u44 Z2251 44),Z3617⟩,⟨⟨Z263,(R (R Z5648 u62 62) u126 126),Z263,Z263⟩,⟨(R u93 Z1287 93),Z6778,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u113 Z2557 113),Z4763⟩,⟨⟨Z508,Z6012,Z508,Z508⟩,⟨(R u93 Z1497 93),Z7247,(R u93 Z1497 93),(R u93 Z1497 93)⟩,Z2884,(R (R Z4937 u20 20) u84 84)⟩,⟨⟨Z696,Z6216,Z696,Z696⟩,⟨(R u104 Z1856 104),Z7626,(R u104 Z1856 104),(R u104 Z1856 104)⟩,Z3284,(R (R Z5163 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z5417 u20 20) u62 62) u84 84) u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1140,Z6532,Z1140,Z1140⟩,(R u109 Z2323 109),Z3763⟩,⟨⟨Z293,Z5732,Z293,Z293⟩,⟨Z1356,Z6838,Z1356,Z1356⟩,Z2628,(R (R Z4788 u20 20) u84 84)⟩,⟨⟨Z544,Z6052,Z544,Z544⟩,⟨(R u29 Z1564 29),Z7357,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u124 Z2988 124),(R (R Z5040 u62 62) u126 126)⟩,⟨⟨(R u16 Z778 16),Z6274,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u104 (R u103 Z2058 103) 104),Z7679,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,Z3328,Z5218⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5479 u62 62) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1198 u71 71) u119 119),Z6670,(R (R Z1198 u71 71) u119 119),(R (R Z1198 u71 71) u119 119)⟩,(R u104 Z2475 104),Z3829⟩,⟨⟨Z359,(R (R Z5800 u62 62) u126 126),Z359,Z359⟩,⟨Z1408,Z6949,Z1408,Z1408⟩,Z2757,Z4831⟩,⟨⟨(R u44 (R u16 Z572 16) 44),(R Z6104 u71 71),(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨Z1650,Z7506,Z1650,Z1650⟩,(R u124 Z3079 124),(R (R Z5078 u20 20) u84 84)⟩,⟨⟨(R u16 Z794 16),Z6378,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u45 Z2084 45),Z7761,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3417,Z5276⟩⟩,⟨⟨⟨Z180,(R (R Z5549 u62 62) u126 126),Z180,Z180⟩,⟨(R Z1226 u20 20),(R Z6700 u119 119),(R Z1226 u20 20),(R Z1226 u20 20)⟩,(R u49 Z2525 49),Z3882⟩,⟨⟨Z459,Z5964,Z459,Z459⟩,⟨(R u124 Z1455 124),(R Z7127 u71 71),(R u124 Z1455 124),(R u124 Z1455 124)⟩,Z2840,(R (R Z4892 u62 62) u126 126)⟩,⟨⟨Z605,(R Z6164 u71 71),Z605,Z605⟩,⟨(R Z1763 u97 97),Z7560,(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u109 (R u93 Z3147 93) 109),Z5120⟩,⟨⟨(R (R Z957 u17 17) u20 20),Z6430,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,(R Z2183 u108 108),Z3527,(R (R Z5328 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z5371 u20 20) u62 62) u84 84) u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1107,Z6488,Z1107,Z1107⟩,(R u44 Z2260 44),Z3635⟩,⟨⟨Z270,(R (R Z5661 u62 62) u126 126),Z270,Z270⟩,⟨Z1315,(R Z6802 u119 119),Z1315,Z1315⟩,(R u49 Z2576 49),Z4769⟩,⟨⟨Z512,Z6020,Z512,Z512⟩,⟨(R u29 Z1502 29),Z7281,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2921 113),(R (R Z4945 u20 20) u84 84)⟩,⟨⟨(R Z719 u80 80),Z6228,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1924,Z7638,Z1924,Z1924⟩,Z3300,Z5179⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5429 u62 62) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1145,Z6552,Z1145,Z1145⟩,(R u45 Z2333 45),Z3793⟩,⟨⟨Z298,Z5739,Z298,Z298⟩,⟨Z1360,Z6869,Z1360,Z1360⟩,(R (R Z2652 u20 20) u60 60),(R (R (R (R Z4797 u20 20) u62 62) u84 84) u126 126)⟩,⟨⟨Z548,Z6060,Z548,Z548⟩,⟨(R u29 Z1569 29),(R Z7388 u119 119),(R u29 Z1569 29),(R u29 Z1569 29)⟩,Z3018,Z5063⟩,⟨⟨(R u16 Z782 16),Z6284,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u104 (R u103 Z2062 103) 104),Z7692,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,Z3351,Z5243⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R (R Z5508 u62 62) u126 126),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1203,Z6678,Z1203,Z1203⟩,(R u49 Z2492 49),Z3847⟩,⟨⟨(R u16 Z367 16),(R (R Z5848 u62 62) u126 126),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1412,Z6982,Z1412,Z1412⟩,(R Z2782 u126 126),(R (R Z4847 u62 62) u126 126)⟩,⟨⟨(R u16 Z576 16),(R Z6118 u71 71),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1657 u80 80),Z7510,(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u124 Z3087 124),Z5088⟩,⟨⟨Z883,(R Z6386 u119 119),Z883,Z883⟩,⟨(R Z2133 u97 97),Z7767,(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3488,(R (R Z5305 u62 62) u126 126)⟩⟩,⟨⟨⟨Z189,(R (R Z5582 u62 62) u126 126),Z189,Z189⟩,⟨Z1235,Z6719,Z1235,Z1235⟩,(R u49 Z2529 49),Z4733⟩,⟨⟨Z486,Z5976,Z486,Z486⟩,⟨(R u93 Z1485 93),(R (R Z7163 u71 71) u119 119),(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2845,Z4904⟩,⟨⟨(R Z615 u108 108),Z6178,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u99 (R Z1815 u97 97) 99),Z7573,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,Z3216,(R (R Z5136 u62 62) u126 126)⟩,⟨⟨(R Z962 u17 17),Z6438,(R Z962 u17 17),(R Z962 u17 17)⟩,Z2187,Z3545,(R (R Z5336 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5345 u20 20) u84 84),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z986 u81 81) u84 84),Z6452,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,(R u99 Z2230 99),Z3582⟩,⟨⟨Z194,Z5610,Z194,Z194⟩,⟨Z1251,(R Z6743 u71 71),Z1251,Z1251⟩,(R u113 Z2550 113),(R (R Z4749 u62 62) u126 126)⟩,⟨⟨Z498,Z5986,Z498,Z498⟩,⟨(R u93 Z1490 93),Z7209,(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2855,(R (R Z4919 u62 62) u126 126)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6188,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u44 Z1838 44),Z7592,(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R (R Z3258 u111 111) u119 119),(R (R Z5146 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R (R Z5380 u20 20) u62 62) u84 84) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1119,Z6512,Z1119,Z1119⟩,(R u45 Z2297 45),Z3677⟩,⟨⟨Z284,(R (R Z5707 u62 62) u126 126),Z284,Z284⟩,⟨Z1327,Z6823,Z1327,Z1327⟩,(R u49 Z2590 49),Z4777⟩,⟨⟨Z535,(R Z6030 u71 71),Z535,Z535⟩,⟨(R u93 Z1529 93),Z7319,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R (R Z2969 u60 60) u62 62),Z4981⟩,⟨⟨(R u16 Z729 16),Z6246,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u104 Z1962 104),(R Z7648 u119 119),(R u104 Z1962 104),(R u104 Z1962 104)⟩,Z3317,(R (R Z5192 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5457,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1155,Z6568,Z1155,Z1155⟩,(R u109 Z2362 109),Z3814⟩,⟨⟨(R Z324 u39 39),Z5749,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1380,(R Z6878 u119 119),Z1380,Z1380⟩,(R u124 Z2668 124),Z4806⟩,⟨⟨Z564,Z6082,Z564,Z564⟩,⟨(R u93 Z1590 93),Z7396,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u124 Z3029 124),(R (R Z5071 u62 62) u126 126)⟩,⟨⟨(R u16 Z787 16),Z6352,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u104 Z2067 104),Z7726,(R u104 Z2067 104),(R u104 Z2067 104)⟩,Z3359,Z5259⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5530 u62 62) u126 126),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1211,Z6684,Z1211,Z1211⟩,(R u113 Z2506 113),Z3855⟩,⟨⟨(R u104 Z398 104),Z5907,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R (R Z1439 u20 20) u60 60),(R Z7027 u119 119),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,Z2796,Z4858⟩,⟨⟨(R u16 Z582 16),(R Z6132 u71 71),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1735 u33 33),Z7529,(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u124 (R Z3099 u108 108) 124),Z5095⟩,⟨⟨(R Z908 u17 17),Z6402,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u44 Z2152 44),Z7841,(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3496,(R (R Z5316 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5353 u20 20) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1076 93),Z6472,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u44 Z2244 44),Z3595⟩,⟨⟨Z247,(R (R Z5636 u62 62) u126 126),Z247,Z247⟩,⟨(R u29 Z1260 29),Z6763,(R u29 Z1260 29),(R u29 Z1260 29)⟩,(R u113 Z2554 113),Z4758⟩,⟨⟨Z502,Z6006,Z502,Z502⟩,⟨(R u93 Z1494 93),Z7232,(R u93 Z1494 93),(R u93 Z1494 93)⟩,Z2879,Z4927⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6210,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u104 (R u99 Z1850 99) 104),(R Z7623 u119 119),(R u104 (R u99 Z1850 99) 104),(R u104 (R u99 Z1850 99) 104)⟩,Z3272,(R (R Z5155 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z5406 u20 20) u62 62) u84 84) u126 126),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1134,Z6524,Z1134,Z1134⟩,(R u109 Z2314 109),Z3739⟩,⟨⟨Z289,Z5719,Z289,Z289⟩,⟨Z1353,Z6829,Z1353,Z1353⟩,(R u113 (R u99 Z2615 99) 113),(R (R Z4785 u20 20) u84 84)⟩,⟨⟨Z541,Z6046,Z541,Z541⟩,⟨Z1553,Z7342,Z1553,Z1553⟩,(R u124 Z2976 124),Z5007⟩,⟨⟨(R (R (R Z772 u71 71) u80 80) u111 111),Z6256,(R (R (R Z772 u71 71) u80 80) u111 111),(R (R (R Z772 u71 71) u80 80) u111 111)⟩,⟨Z1969,(R Z7674 u119 119),Z1969,Z1969⟩,Z3321,(R (R Z5203 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5464,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1195 u71 71),(R Z6660 u119 119),(R Z1195 u71 71),(R Z1195 u71 71)⟩,(R u45 Z2394 45),Z3825⟩,⟨⟨(R u16 Z355 16),(R (R Z5781 u62 62) u126 126),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1396,(R Z6896 u71 71),Z1396,Z1396⟩,Z2734,Z4817⟩,⟨⟨Z568,Z6090,Z568,Z568⟩,⟨Z1606,Z7496,Z1606,Z1606⟩,(R u124 Z3034 124),(R (R Z5075 u20 20) u84 84)⟩,⟨⟨(R u16 Z791 16),Z6360,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u104 Z2072 104),Z7757,(R u104 Z2072 104),(R u104 Z2072 104)⟩,Z3382,(R (R Z5266 u62 62) u126 126)⟩⟩,⟨⟨⟨Z172,Z5536,Z172,Z172⟩,⟨Z1221,(R Z6694 u119 119),Z1221,Z1221⟩,Z2522,Z3875⟩,⟨⟨Z429,(R Z5958 u71 71),Z429,Z429⟩,⟨(R u124 Z1449 124),(R Z7112 u71 71),(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R Z2811 u39 39),Z4867⟩,⟨⟨Z593,(R (R Z6154 u71 71) u119 119),Z593,Z593⟩,⟨(R Z1760 u97 97),Z7556,(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u124 (R Z3103 u108 108) 124),Z5106⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z6412,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z2179,Z7847,Z2179,Z2179⟩,Z3503,(R (R Z5322 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5362 u20 20) u84 84),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1095,(R Z6480 u119 119),Z1095,Z1095⟩,(R u44 Z2253 44),Z3619⟩,⟨⟨Z267,(R (R Z5652 u62 62) u126 126),Z267,Z267⟩,⟨(R u93 Z1293 93),Z6794,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u113 Z2558 113),(R (R Z4766 u62 62) u126 126)⟩,⟨⟨Z509,(R Z6014 u119 119),Z509,Z509⟩,⟨(R u93 Z1498 93),Z7251,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u104 Z2885 104),(R (R Z4938 u20 20) u84 84)⟩,⟨⟨Z714,(R Z6218 u119 119),Z714,Z714⟩,⟨(R u104 Z1857 104),(R Z7629 u119 119),(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u124 Z3296 124),Z5172⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5420,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1142,Z6546,Z1142,Z1142⟩,(R u109 Z2324 109),Z3765⟩,⟨⟨Z295,Z5734,Z295,Z295⟩,⟨Z1357,Z6843,Z1357,Z1357⟩,(R Z2649 u60 60),(R (R Z4789 u20 20) u84 84)⟩,⟨⟨Z545,Z6054,Z545,Z545⟩,⟨(R u29 Z1566 29),Z7361,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R Z2997 u126 126),(R (R Z5045 u62 62) u126 126)⟩,⟨⟨(R u16 Z779 16),Z6276,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u104 (R u103 Z2059 103) 104),Z7680,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,Z3333,(R (R Z5220 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R (R Z5492 u62 62) u126 126),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R (R Z1199 u71 71) u119 119),Z6672,(R (R Z1199 u71 71) u119 119),(R (R Z1199 u71 71) u119 119)⟩,(R (R (R Z2484 u80 80) u108 108) u111 111),Z3830⟩,⟨⟨(R u16 Z361 16),(R (R Z5805 u62 62) u126 126),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1409,Z6953,Z1409,Z1409⟩,Z2764,Z4834⟩,⟨⟨Z573,(R Z6108 u71 71),Z573,Z573⟩,⟨(R Z1653 u80 80),Z7507,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u124 Z3080 124),(R (R Z5082 u20 20) u84 84)⟩,⟨⟨(R u16 Z795 16),Z6380,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u109 Z2110 109),Z7762,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3427,(R (R Z5283 u62 62) u126 126)⟩⟩,⟨⟨⟨Z182,(R (R Z5570 u62 62) u126 126),Z182,Z182⟩,⟨(R Z1227 u20 20),Z6704,(R Z1227 u20 20),(R Z1227 u20 20)⟩,(R u49 Z2526 49),Z3883⟩,⟨⟨Z478,Z5966,Z478,Z478⟩,⟨(R u124 Z1458 124),(R Z7132 u71 71),(R u124 Z1458 124),(R u124 Z1458 124)⟩,Z2841,(R (R Z4896 u62 62) u126 126)⟩,⟨⟨(R Z612 u80 80),(R Z6168 u71 71),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u103 (R u99 Z1796 99) 103),(R Z7563 u119 119),(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,(R u109 (R u93 Z3150 93) 109),(R (R Z5125 u62 62) u126 126)⟩,⟨⟨(R (R Z958 u17 17) u20 20),Z6432,(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,(R Z2184 u108 108),Z3528,(R (R Z5329 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5375 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1108,Z6492,Z1108,Z1108⟩,(R (R u44 Z2265 44) u60 60),Z3637⟩,⟨⟨Z275,Z5666,Z275,Z275⟩,⟨Z1318,Z6805,Z1318,Z1318⟩,(R u49 Z2577 49),Z4770⟩,⟨⟨Z519,Z6022,Z519,Z519⟩,⟨(R u29 Z1505 29),Z7282,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2927 113),(R (R Z4946 u20 20) u84 84)⟩,⟨⟨(R Z720 u80 80),Z6232,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1931,(R Z7639 u119 119),Z1931,Z1931⟩,(R u124 Z3307 124),(R (R Z5181 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5436,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1146,(R Z6554 u119 119),Z1146,Z1146⟩,(R u45 Z2334 45),Z3794⟩,⟨⟨Z299,(R (R Z5741 u62 62) u126 126),Z299,Z299⟩,⟨Z1363,Z6873,Z1363,Z1363⟩,(R (R Z2653 u20 20) u60 60),(R (R Z4798 u20 20) u84 84)⟩,⟨⟨Z551,Z6062,Z551,Z551⟩,⟨(R u93 Z1580 93),Z7389,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R Z3020 u60 60),Z5064⟩,⟨⟨(R u16 Z783 16),Z6288,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u104 (R u103 Z2063 103) 104),(R Z7693 u119 119),(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,Z3352,(R (R Z5245 u62 62) u126 126)⟩⟩,⟨⟨⟨Z141,Z5514,Z141,Z141⟩,⟨Z1204,Z6680,Z1204,Z1204⟩,(R u49 Z2495 49),Z3849⟩,⟨⟨(R u16 Z370 16),(R (R Z5852 u62 62) u126 126),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1413,Z6991,Z1413,Z1413⟩,(R Z2784 u126 126),Z4850⟩,⟨⟨(R u44 (R u16 Z578 16) 44),(R Z6120 u71 71),(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨(R Z1658 u80 80),Z7511,(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u124 Z3089 124),Z5089⟩,⟨⟨(R (R Z904 u17 17) u20 20),(R Z6388 u119 119),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨Z2136,Z7768,Z2136,Z2136⟩,Z3489,(R (R Z5308 u62 62) u126 126)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5586 u62 62) u126 126),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1236,Z6721,Z1236,Z1236⟩,(R u49 Z2530 49),Z4734⟩,⟨⟨Z488,Z5978,Z488,Z488⟩,⟨(R u93 Z1486 93),(R Z7165 u71 71),(R u93 Z1486 93),(R u93 Z1486 93)⟩,Z2847,(R (R Z4905 u20 20) u84 84)⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z6180,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1818,(R Z7574 u119 119),Z1818,Z1818⟩,Z3233,Z5138⟩,⟨⟨Z979,Z6440,Z979,Z979⟩,(R Z2188 u108 108),Z3547,(R (R (R (R Z5338 u20 20) u62 62) u84 84) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18531 ok18531)
