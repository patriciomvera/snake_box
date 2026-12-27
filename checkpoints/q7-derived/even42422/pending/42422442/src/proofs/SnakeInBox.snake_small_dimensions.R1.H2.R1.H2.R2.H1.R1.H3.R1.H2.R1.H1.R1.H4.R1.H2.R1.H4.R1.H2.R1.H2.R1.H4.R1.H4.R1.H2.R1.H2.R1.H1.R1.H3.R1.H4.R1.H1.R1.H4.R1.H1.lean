import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1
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
private def s30782 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17114718431) (lf 9002803819577788989454) (lf 57349)) (node (lf 6510092319) (lf 918839882200670272) (lf 6510092319) (lf 6510092319)) (node (lf 2056383) (lf 8264952087519248678956) (lf 2056383) (lf 2056383)) (node (lf 14832804045) (lf 747682759824424974) (lf 14832804045) (lf 14832804045))) (node (node (lf 9740205143286557491204) (lf 3457327) (lf 130851950936086) (lf 9740205143286557491204)) (node (lf 1044931881714614408) (lf 9371657641756916432920) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 680003) (lf 8855446057362144362542) (lf 680003) (lf 680003)) (node (lf 7449944167) (lf 16845684774) (lf 7449944167) (lf 7449944167))) (node (node (lf 663561) (lf 3244399) (lf 135251742343216) (lf 663561)) (node (lf 131403384971407) (lf 7084333436405832597532) (lf 131403384971407) (lf 131403384971407)) (node (lf 15772246155) (lf 8855355995265201438784) (lf 15772246155) (lf 15772246155)) (node (lf 9298240007368016167084) (lf 1071971070926241872) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 118208171532423) (lf 810734798842003486) (lf 118208171532423) (lf 118208171532423)) (node (lf 9002857884217955877012) (lf 9297942726354516951070) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726246480931749908) (lf 9371909876321398472788) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 68727329169461) (lf 6051171644292049518604) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 1335435) (lf 1974497) (lf 130851414065166) (lf 1335435)) (node (lf 1351717) (lf 13691805772) (lf 1351717) (lf 1351717)) (node (lf 4094009373) (lf 112161729380396) (lf 4094009373) (lf 4094009373)) (node (lf 14967038111) (lf 1130493676355878932) (lf 14967038111) (lf 14967038111))) (node (node (lf 7453250302387237781643) (lf 3408193) (lf 6789194543922755797030) (lf 7453250302387237781643)) (node (lf 24741897609229) (lf 8855247886883911794712) (lf 24741897609229) (lf 24741897609229)) (node (lf 125908377247941) (lf 112162266251316) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911015) (lf 11812429872) (lf 16040911015) (lf 16040911015))) (node (node (lf 46731190542357) (lf 3375485) (lf 127555697705016) (lf 46731190542357)) (node (lf 7583703087) (lf 7822284264148849655836) (lf 7583703087) (lf 7583703087)) (node (lf 130305886871749) (lf 9298167925027583557696) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203773452463) (lf 1071986464089030764) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3825410069) (lf 783720904101576748) (lf 3825410069) (lf 3825410069)) (node (lf 135801968320663) (lf 7379562407478526738462) (lf 135801968320663) (lf 135801968320663)) (node (lf 12618104422856248672278) (lf 1130484879457419272) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 69826975260727) (lf 6494001588452941152268) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 11074084997) (lf 3326217) (lf 107762072190996) (lf 11074084997)) (node (lf 10847144912193109418018) (lf 17046683715) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 4362592303) (lf 9371954890327439704108) (lf 4362592303) (lf 4362592303)) (node (lf 1990887) (lf 1130512368188047382) (lf 1990887) (lf 1990887))) (node (node (lf 918820095354028164) (lf 3457357) (lf 114360350015526) (lf 918820095354028164)) (node (lf 130304007577765) (lf 9371864807339775852568) (lf 130304007577765) (lf 130304007577765)) (node (lf 963880284776317062) (lf 9298239976024551850036) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638241481) (lf 16845832248) (lf 15638241481) (lf 15638241481))) (node (node (lf 117110136316053) (lf 864780748853870616) (lf 8707908145663846449220) (lf 117110136316053)) (node (lf 1466419) (lf 139648446742556) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898083468) (lf 9372026963314640552008) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129722499121) (lf 81372987424776) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1286299) (lf 1144008874291871788) (lf 1286299) (lf 1286299)) (node (lf 101717107974297) (lf 9371864810638310735902) (lf 101717107974297) (lf 101717107974297)) (node (lf 778323) (lf 1130533257969762312) (lf 778323) (lf 778323)) (node (lf 16577896681) (lf 8707691942095406694412) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 2617434119) (lf 3195173) (lf 9076590800270807924758) (lf 2617434119)) (node (lf 11879637129) (lf 7084252369413516525592) (lf 11879637129) (lf 11879637129)) (node (lf 12819226783) (lf 9371810776238875213870) (lf 12819226783) (lf 12819226783)) (node (lf 7315693605) (lf 16845668388) (lf 7315693605) (lf 7315693605))) (node (node (lf 783713206178758790) (lf 3490145) (lf 107763951239216) (lf 783713206178758790)) (node (lf 26941189316623) (lf 7084261378811794538524) (lf 26941189316623) (lf 26941189316623)) (node (lf 110514274869385) (lf 123157516910646) (lf 110514274869385) (lf 110514274869385)) (node (lf 68727060930637) (lf 1130538759554515012) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 47832447049751) (lf 864776894858919964) (lf 130855843250256) (lf 47832447049751)) (node (lf 64324987297813) (lf 7084324430306089467934) (lf 64324987297813) (lf 64324987297813)) (node (lf 131956429430988) (lf 9298167931624653324364) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507057660081) (lf 8707691939896383438856) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 6375596055) (lf 12080930868) (lf 6375596055) (lf 6375596055)) (node (lf 12953526425) (lf 9371954882630858309662) (lf 12953526425) (lf 12953526425)) (node (lf 2056395) (lf 1130512367516958732) (lf 2056395) (lf 2056395)) (node (lf 14020088513050675347548) (lf 8707908114877520871436) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 155659) (lf 17114833121) (lf 7674728318260832927758) (lf 155659)) (node (lf 794653) (lf 13087801408) (lf 794653) (lf 794653)) (node (lf 1400987) (lf 7084369473998944649260) (lf 1400987) (lf 1400987)) (node (lf 14832738461) (lf 828747553117241358) (lf 14832738461) (lf 14832738461))) (node (node (lf 10268778629) (lf 3424565) (lf 96768029491236) (lf 10268778629)) (node (lf 3154485291) (lf 8855211858086892765208) (lf 3154485291) (lf 3154485291)) (node (lf 1728707) (lf 9372080992216517935150) (lf 1728707) (lf 1728707)) (node (lf 65427989127239) (lf 1071947981182058534) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 1543675923) (lf 3408241) (lf 9003074054247129382960) (lf 1543675923)) (node (lf 7010555477762724118670) (lf 9297942725255005323292) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928820162629) (lf 117660629778496) (lf 59928820162629) (lf 59928820162629)) (node (lf 9298240007367613317292) (lf 15570526312) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 7896026205551489900690) (lf 918821190502998046) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 65424767508519) (lf 98966650126366) (lf 65424767508519) (lf 65424767508519)) (node (lf 134705007206597) (lf 9372081013107238862932) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443662549) (lf 7305550241306580729868) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 1089541) (lf 1144052859925168320) (lf 82473304375316) (lf 1089541)) (node (lf 10773348923200854310916) (lf 14228414548) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953559213) (lf 116559775957036) (lf 12953559213) (lf 12953559213)) (node (lf 15101321425) (lf 1130500273425743892) (lf 15101321425) (lf 15101321425))) (node (node (lf 5167620109) (lf 3178821) (lf 9076590809066900946982) (lf 5167620109)) (node (lf 59926672416781) (lf 9297978751853001097240) (lf 59926672416781) (lf 59926672416781)) (node (lf 8412634141899923931268) (lf 9298077846437966217268) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266164902) (lf 1062946276330831899) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 83418980840616371656237074) (lf 3473789) (lf 108864805060676) (lf 83418980840616371656237074)) (node (lf 7583834161) (lf 9371810766343270563868) (lf 7583834161) (lf 7583834161)) (node (lf 130306155323589) (lf 9372081002112122585152) (lf 130306155323589) (lf 130306155323589)) (node (lf 1144046262788374702) (lf 1130538762373087342) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 101715094462613) (lf 819749701120606252) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076626847213796245654) (lf 8265006123018195828766) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804653068487) (lf 792718755695558664) (lf 135804653068487) (lf 135804653068487)) (node (lf 13798700558169410289718) (lf 8707610877302113878028) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 13221601413) (lf 3408145) (lf 127553281785876) (lf 13221601413)) (node (lf 11745419399) (lf 1008923970718318659) (lf 11745419399) (lf 11745419399)) (node (lf 4228309023) (lf 7084369475098456277038) (lf 4228309023) (lf 4228309023)) (node (lf 1925315) (lf 1130533258909286422) (lf 1925315) (lf 1925315))) (node (node (lf 918828892453707908) (lf 3424597) (lf 129753513033766) (lf 918828892453707908)) (node (lf 130304812884133) (lf 131951596797976) (lf 130304812884133) (lf 130304812884133)) (node (lf 1646665) (lf 7822284278442500816950) (lf 1646665) (lf 1646665)) (node (lf 1908937) (lf 891820488761327684) (lf 1908937) (lf 1908937))) (node (node (lf 6641530511650192507012) (lf 13087473688) (lf 8707800060372300988486) (lf 6641530511650192507012)) (node (lf 16308936883) (lf 9298113862040845713436) (lf 16308936883) (lf 16308936883)) (node (lf 5436448841) (lf 123158993305676) (lf 5436448841) (lf 5436448841)) (node (lf 13577312604388730732592) (lf 7305586267904576503816) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1946329101) (lf 918841538044854318) (lf 1946329101) (lf 1946329101)) (node (lf 12953526455) (lf 131951999451166) (lf 12953526455) (lf 12953526455)) (node (lf 1827037) (lf 698136016963354636) (lf 1827037) (lf 1827037)) (node (lf 2007273) (lf 7674737324360576057356) (lf 2007273) (lf 2007273)))) (node (node (node (lf 10134560903) (lf 3326245) (lf 107762206408726) (lf 10134560903)) (node (lf 15637733513) (lf 8264843990133075312664) (lf 15637733513) (lf 15637733513)) (node (lf 1581121) (lf 7896125293534955274286) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 1071946881670430756) (lf 15906709733) (lf 15906709733))) (node (node (lf 122889) (lf 3309923) (lf 8560181059691454447664) (lf 122889)) (node (lf 61026049777679) (lf 7895918118056491204636) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107132035269) (lf 8265096208204882935862) (lf 128107132035269) (lf 128107132035269)) (node (lf 110016382146554406048989228) (lf 16845946950) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 87421443301523) (lf 10469531676) (lf 8781695128555888640080) (lf 87421443301523)) (node (lf 99517816152213) (lf 7895981169550786134046) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839167571) (lf 138552693194836) (lf 5839167571) (lf 5839167571)) (node (lf 8892402629997261095088) (lf 108860778528776) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 999886538786652302) (lf 1080962877555081268) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 516147) (lf 6641611587432091074604) (lf 516147) (lf 516147)) (node (lf 6510321749) (lf 16845471756) (lf 6510321749) (lf 6510321749)) (node (lf 114852565098911132447113276) (lf 7674584203072756809742) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1204357) (lf 17114734817) (lf 114358739402766) (lf 1204357)) (node (lf 6510092313) (lf 1080969474624847936) (lf 6510092313) (lf 6510092313)) (node (lf 1548349) (lf 105564659515436) (lf 1548349) (lf 1548349)) (node (lf 8523620447) (lf 1130512367651176462) (lf 8523620447) (lf 8523620447))) (node (node (lf 900803497552822404) (lf 3211577) (lf 107763145932836) (lf 900803497552822404)) (node (lf 11745468587) (lf 7084333434206809341976) (lf 11745468587) (lf 11745468587)) (node (lf 46734143692805) (lf 7527136372163099492404) (lf 46734143692805) (lf 46734143692805)) (node (lf 7986798631) (lf 828759092217905179) (lf 7986798631) (lf 7986798631))) (node (node (lf 14161191059) (lf 3277173) (lf 9076680890955053170744) (lf 14161191059)) (node (lf 8781505959783715618958) (lf 7084369465202851627036) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344827939109294114947140) (lf 139650862661696) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826572574767) (lf 16846274670) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1253401) (lf 1008893184392323102) (lf 1253401) (lf 1253401)) (node (lf 65424633159703) (lf 7084369466302363254814) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269653364932) (lf 9372081019704308629600) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16980549813) (lf 8781289767206029213708) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 4630585349) (lf 3293443) (lf 6789194534027151147028) (lf 4630585349)) (node (lf 15369347237) (lf 15033720928) (lf 15369347237) (lf 15369347237)) (node (lf 12685058205) (lf 8265096202707324796972) (lf 12685058205) (lf 12685058205)) (node (lf 876645) (lf 16845537300) (lf 876645) (lf 876645))) (node (node (lf 95118293049483) (lf 3162439) (lf 7674728331454972461094) (lf 95118293049483)) (node (lf 90673421184014633310388236) (lf 7822284261949826400280) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 56630687899719) (lf 131953475846196) (lf 56630687899719) (lf 56630687899719)) (node (lf 13282160193960349040712) (lf 1071953478740197424) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 117108257235091) (lf 3383707) (lf 8560226106682844512324) (lf 117108257235091)) (node (lf 132503030849709) (lf 8265060165114212745244) (lf 132503030849709) (lf 132503030849709)) (node (lf 130306960629957) (lf 138551887888456) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856946281) (lf 76974940848136) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 84122707067016) (lf 11544059948) (lf 84122707067016) (lf 84122707067016)) (node (lf 31339772813337) (lf 109961766567966) (lf 31339772813337) (lf 31339772813337)) (node (lf 1108007568553951382) (lf 1130511267736879112) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17114783975) (lf 96766418878476) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 7231862348606289805445) (lf 3277079) (lf 7674584207470803320854) (lf 7231862348606289805445)) (node (lf 100617059360903) (lf 1135030259721961539) (lf 100617059360903) (lf 100617059360903)) (node (lf 8523341855) (lf 9297978763947629002798) (lf 8523341855) (lf 8523341855)) (node (lf 1597603) (lf 1130494776941264932) (lf 1597603) (lf 1597603))) (node (node (lf 9961448981879698046982) (lf 3490135) (lf 8781713119864653971494) (lf 9961448981879698046982)) (node (lf 8707709976289488486564) (lf 8855392002071987912728) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729796874311) (lf 9371810780636921724982) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906726091) (lf 16845930564) (lf 15906726091) (lf 15906726091))) (node (node (lf 7822230220957683957892) (lf 711654507528044572) (lf 130855172161606) (lf 7822230220957683957892)) (node (lf 8929043885775664726162) (lf 9298122869240100470812) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510223433) (lf 7896161338824648720460) (lf 6510223433) (lf 6510223433)) (node (lf 132507192074449) (lf 7305658325498614562824) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 121506572181645) (lf 1008901984982138926) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953526453) (lf 8855392005370522796062) (lf 12953526453) (lf 12953526453)) (node (lf 1810587) (lf 1130493675819008012) (lf 1810587) (lf 1810587)) (node (lf 2056315) (lf 8560226075896518934540) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11208351879) (lf 3260711) (lf 8560181045397803286550) (lf 11208351879)) (node (lf 12416491657) (lf 6346391613663047041048) (lf 12416491657) (lf 12416491657)) (node (lf 12953575601) (lf 123156980039726) (lf 12953575601) (lf 12953575601)) (node (lf 16443613413) (lf 792724804284579878) (lf 16443613413) (lf 16443613413))) (node (node (lf 663567) (lf 3228009) (lf 8560226095687728234544) (lf 663567)) (node (lf 91277957943850287122137102) (lf 9371657643955939688476) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1044949476249747652) (lf 109964048269376) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 130307900154029) (lf 1071965573368102982) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 100615985504407) (lf 1080953531236483100) (lf 130857453863016) (lf 100615985504407)) (node (lf 134702591025317) (lf 9371720695450234617886) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309215443) (lf 138552827412566) (lf 16309215443) (lf 16309215443)) (node (lf 16443662515) (lf 9002947931467330224136) (lf 16443662515) (lf 16443662515))) (node (node (lf 253981) (lf 900827140072210486) (lf 253981) (lf 253981)) (node (lf 1564861) (lf 8855220876281263800364) (lf 1564861) (lf 1564861)) (node (lf 6241820749) (lf 1130533258238197772) (lf 6241820749) (lf 6241820749)) (node (lf 9335178535360133824700) (lf 91268994875406) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1204359) (lf 2072801) (lf 9002947934765865107470) (lf 1204359)) (node (lf 1351843) (lf 13423370312) (lf 1351843) (lf 1351843)) (node (lf 8389140541) (lf 9298023798844391161900) (lf 8389140541) (lf 8389140541)) (node (lf 15101321431) (lf 1062934733740933134) (lf 15101321431) (lf 15101321431))) (node (node (lf 11476770955) (lf 3473723) (lf 129753378816036) (lf 11476770955)) (node (lf 15772016811) (lf 7084360455804573614104) (lf 15772016811) (lf 15772016811)) (node (lf 117111747322053) (lf 8265006135112823734324) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257863) (lf 891809493645049904) (lf 15638257863) (lf 15638257863))) (node (node (lf 7748434236364146507923) (lf 3342711) (lf 8781541992974418231352) (lf 7748434236364146507923)) (node (lf 3288719405) (lf 9297978754052024352796) (lf 3288719405) (lf 3288719405)) (node (lf 100344827939109294114897932) (lf 9371900858127027437632) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507192090799) (lf 1130533264412213352) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1677910025) (lf 1080950779504255006) (lf 1677910025) (lf 1677910025)) (node (lf 101717107859607) (lf 8264961087021922041886) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269653250196) (lf 698134917183275016) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139104664330421) (lf 6493992581253686394892) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 9002803822876323872788) (lf 4630683653)) (node (lf 125906229502117) (lf 16107044931) (lf 125906229502117) (lf 125906229502117)) (node (lf 16980091037) (lf 8855401020266358947884) (lf 16980091037) (lf 16980091037)) (node (lf 1990885) (lf 738675561106538518) (lf 1990885) (lf 1990885))) (node (node (lf 112710479093893) (lf 3293515) (lf 108862791794726) (lf 112710479093893)) (node (lf 130303739125925) (lf 9371810764144247308312) (lf 130303739125925) (lf 130303739125925)) (node (lf 127008023060679) (lf 8855401024664405458996) (lf 127008023060679) (lf 127008023060679)) (node (lf 1621357445551800392) (lf 1107982275759226928) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 99516339658901) (lf 3506559) (lf 129755526299716) (lf 99516339658901)) (node (lf 16174686381) (lf 117658213859356) (lf 16174686381) (lf 16174686381)) (node (lf 8117504253868195217548) (lf 8855446071655795523656) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856913457) (lf 8707502788712033533960) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 101165338624136) (lf 1080971124496269356) (lf 101165338624136) (lf 101165338624136)) (node (lf 1405154423445291032) (lf 7896125284738862252062) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 778333) (lf 10402988040) (lf 778333) (lf 778333)) (node (lf 16577781943) (lf 9002803818478277361676) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 2617319431) (lf 3408159) (lf 7674593214670058078230) (lf 2617319431)) (node (lf 12416508069) (lf 5829873772398985314328) (lf 12416508069) (lf 12416508069)) (node (lf 17114341567) (lf 7896071250339426730030) (lf 17114341567) (lf 17114341567)) (node (lf 7852597349) (lf 1130504672546062372) (lf 7852597349) (lf 7852597349))) (node (node (lf 86871016292486) (lf 3318163) (lf 8781478938181588418608) (lf 86871016292486)) (node (lf 8707709976289488437388) (lf 9298239960631389061144) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535120437257) (lf 9371846809433940754486) (lf 44535120437257) (lf 44535120437257)) (node (lf 9224444023324234301610) (lf 1130533261996294212) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 47830836387863) (lf 878297595318222876) (lf 8781695123058330501190) (lf 47830836387863)) (node (lf 64324987412517) (lf 9371954881531346681884) (lf 64324987412517) (lf 64324987412517)) (node (lf 132505178579145) (lf 9371900864724097204300) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175177961) (lf 8707655911099364409352) (lf 16175177961) (lf 16175177961))) (node (node (lf 990895282651873420) (lf 819754099167117364) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1515701) (lf 8855401012569777553438) (lf 1515701) (lf 1515701)) (node (lf 1826971) (lf 1130500272888872972) (lf 1826971) (lf 1826971)) (node (lf 2089211) (lf 129751768203276) (lf 2089211) (lf 2089211)))) (node (node (node (lf 13356032135) (lf 3391789) (lf 8560226081394077073430) (lf 13356032135)) (node (lf 15637815433) (lf 86871619387416) (lf 15637815433) (lf 15637815433)) (node (lf 1597507) (lf 8855392014166615818286) (lf 1597507) (lf 1597507)) (node (lf 16443547813) (lf 1130511269750145062) (lf 16443547813) (lf 16443547813))) (node (node (lf 401421) (lf 3195245) (lf 127555160834096) (lf 401421)) (node (lf 105015240155279) (lf 7895981168451274506268) (lf 105015240155279) (lf 105015240155279)) (node (lf 1044949476249731208) (lf 112163071557696) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 139104127590573) (lf 13959299099) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 118209782161559) (lf 1144003926019784732) (lf 134156257230956) (lf 118209782161559)) (node (lf 6936804533563976614036) (lf 7822203200455068467230) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327135043605) (lf 139653010145376) (lf 64327135043605) (lf 64327135043605)) (node (lf 9224480056519836713138) (lf 130851011411976) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 4362330137) (lf 1008906383028650038) (lf 4362330137) (lf 4362330137)) (node (lf 2056381) (lf 7527082324569524437036) (lf 2056381) (lf 2056381)) (node (lf 15101305045) (lf 1130538755796418572) (lf 15101305045) (lf 15101305045)) (node (lf 14093884496544902398014) (lf 96766553096206) (lf 14093884496544902398014) (lf 14093884496544902398014)))))) (node (node (node (node (node (lf 155653) (lf 17114718399) (lf 9076590795872761413646) (lf 155653)) (node (lf 237593) (lf 12885426211) (lf 237593) (lf 237593)) (node (lf 1466539) (lf 8855247897879028072492) (lf 1466539) (lf 1466539)) (node (lf 16980353237) (lf 1130494775464869902) (lf 16980353237) (lf 16980353237))) (node (node (lf 10268778631) (lf 3211569) (lf 91270471270436) (lf 10268778631)) (node (lf 1044936279761125512) (lf 6715389545532692463640) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1614019) (lf 9298167915131978907694) (lf 1614019) (lf 1614019)) (node (lf 7986815079) (lf 1130531060959739942) (lf 7986815079) (lf 7986815079))) (node (node (lf 5436219401) (lf 3285391) (lf 8707908134668730171440) (lf 5436219401)) (node (lf 131404458746023) (lf 95667980976156) (lf 131404458746023) (lf 131404458746023)) (node (lf 1053954476615417994) (lf 9298077853035035983936) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 8855504637150434525356) (lf 1130534362313244752) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 118209782210711) (lf 864780749256523806) (lf 118209782210711) (lf 118209782210711)) (node (lf 9002857885867424645268) (lf 9371729702649489375262) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470319301) (lf 8855446078252865290324) (lf 134704470319301) (lf 134704470319301)) (node (lf 13724936101522781798484) (lf 6124958620587021942796) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 1597579) (lf 1974465) (lf 135249460641806) (lf 1597579)) (node (lf 29140078338053) (lf 954875276826345539) (lf 29140078338053) (lf 29140078338053)) (node (lf 8389107757) (lf 7822338316140471222316) (lf 8389107757) (lf 8389107757)) (node (lf 17114587295) (lf 1130494775867523092) (lf 17114587295) (lf 17114587295))) (node (node (lf 1155085) (lf 3473729) (lf 7674638259462424887334) (lf 1155085)) (node (lf 59926403964965) (lf 7084369463003828371480) (lf 59926403964965) (lf 59926403964965)) (node (lf 117111747289221) (lf 7896125296833490157620) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577781959) (lf 16845766704) (lf 16577781959) (lf 16577781959))) (node (node (lf 46732801155093) (lf 3391869) (lf 129754720993336) (lf 46732801155093)) (node (lf 4362477613) (lf 8265006121918684200988) (lf 4362477613) (lf 4362477613)) (node (lf 112713566560397) (lf 9371954901322555981888) (lf 112713566560397) (lf 112713566560397)) (node (lf 1144046262788374758) (lf 1130534364192292972) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 31337759285257) (lf 783720897659125804) (lf 31337759285257) (lf 31337759285257)) (node (lf 7010591510958326464662) (lf 7527136360068471586846) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164807) (lf 1130485978969063432) (lf 135804116164807) (lf 135804116164807)) (node (lf 69826975162455) (lf 6789149493632830849036) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 13221568645) (lf 3244301) (lf 108861583835156) (lf 13221568645)) (node (lf 10847144907794593103878) (lf 1008922871206674499) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4362592287) (lf 9372026947921477763116) (lf 4362592287) (lf 4362592287)) (node (lf 1892547) (lf 10403102742) (lf 1892547) (lf 1892547))) (node (node (lf 918828891447050372) (lf 3490125) (lf 8707800042780114944038) (lf 918828891447050372)) (node (lf 130304812916909) (lf 116558433779736) (lf 130304812916909) (lf 130304812916909)) (node (lf 1035937878814244998) (lf 7379562420672666271798) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1908965) (lf 1130534360702631992) (lf 1908965) (lf 1908965))) (node (node (lf 99516339626117) (lf 864774695835664408) (lf 8781713136357328388164) (lf 99516339626117)) (node (lf 3691421747) (lf 7896161312436369653788) (lf 3691421747) (lf 3691421747)) (node (lf 1712209) (lf 9372081006510169096264) (lf 1712209) (lf 1712209)) (node (lf 62129454063665) (lf 8707529810309797806088) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1302683) (lf 810743601377476654) (lf 1302683) (lf 1302683)) (node (lf 12416639157) (lf 116558836432926) (lf 12416639157) (lf 12416639157)) (node (lf 778315) (lf 1130534357481406472) (lf 778315) (lf 778315)) (node (lf 16577896633) (lf 7674728317161321299980) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 4764917767) (lf 3227941) (lf 7231952421693516349462) (lf 4764917767)) (node (lf 15637815463) (lf 7379400274593406222360) (lf 15637815463) (lf 15637815463)) (node (lf 17114325167) (lf 109962840309806) (lf 17114325167) (lf 17114325167)) (node (lf 7852564549) (lf 1044925283906158628) (lf 7852564549) (lf 7852564549))) (node (node (lf 1006739465) (lf 3514795) (lf 8707746005082144538672) (lf 1006739465)) (node (lf 61026184060967) (lf 7526983236581629083676) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107132035271) (lf 131953610063926) (lf 128107132035271) (lf 128107132035271)) (node (lf 68727060930605) (lf 936857584546742342) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 47832446984199) (lf 918820090991370268) (lf 134154378182736) (lf 47832446984199)) (node (lf 93091568025198314593337380) (lf 7527046288075924013086) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 131956429430984) (lf 9371954907919625748556) (lf 131956429430984) (lf 131956429430984)) (node (lf 16175145169) (lf 8781478916191355863048) (lf 16175145169) (lf 16175145169))) (node (node (lf 86441664369572064459407374) (lf 12080144436) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1515673) (lf 9298239963929923944478) (lf 1515673) (lf 1515673)) (node (lf 1663131) (lf 936833944040112140) (lf 1663131) (lf 1663131)) (node (lf 14020088513050675347516) (lf 8781713105571002810380) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2089201) (lf 107761669537806) (lf 77978150488493595035746308)) (node (lf 6510092317) (lf 954868679756505152) (lf 6510092317) (lf 6510092317)) (node (lf 2056363) (lf 8264961094718503436332) (lf 2056363) (lf 2056363)) (node (lf 16980353181) (lf 1130504671069667342) (lf 16980353181) (lf 16980353181))) (node (node (lf 110511187370117) (lf 3359031) (lf 8707655926492527198244) (lf 110511187370117)) (node (lf 3020251147) (lf 9297933715856727310360) (lf 3020251147) (lf 3020251147)) (node (lf 1613893) (lf 7084369478396991160372) (lf 1613893) (lf 1613893)) (node (lf 7449927751) (lf 1130534359494672422) (lf 7449927751) (lf 7449927751))) (node (node (lf 82814444134824463330082835) (lf 3457393) (lf 9076870037741356564528) (lf 82814444134824463330082835)) (node (lf 8781505959783715651750) (lf 6715425576528734748700) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535388872717) (lf 123158187999296) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 16846225512) (lf 1957999) (lf 1957999))) (node (node (lf 7896026202252887867526) (lf 10940039198) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 65424767508503) (lf 8264952079822667284510) (lf 65424767508503) (lf 65424767508503)) (node (lf 121510330671253) (lf 8855446079352376918102) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443662517) (lf 78074720927756) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 872488965) (lf 3187075) (lf 6493992585651732906004) (lf 872488965)) (node (lf 10773348927598900822020) (lf 14227767363) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953559197) (lf 117659287601196) (lf 12953559197) (lf 12953559197)) (node (lf 15101305041) (lf 1130504671472320532) (lf 15101305041) (lf 15101305041))) (node (node (lf 5167751181) (lf 3195205) (lf 7231952430489609371686) (lf 5167751181)) (node (lf 59926403915789) (lf 7379562404179991855128) (lf 59926403915789) (lf 59926403915789)) (node (lf 8412670170696942895236) (lf 116560312827956) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1908841) (lf 1062946279485440048) (lf 1908841) (lf 1908841))) (node (node (lf 83418980840616371656237060) (lf 3506557) (lf 9002902928456405270596) (lf 83418980840616371656237060)) (node (lf 11216124835161333678124) (lf 109961632350236) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 114912724033677) (lf 9371864833728054919240) (lf 114912724033677) (lf 114912724033677)) (node (lf 1144046262788341934) (lf 1130538762775740532) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 101715094462601) (lf 864785697394393132) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653869361651826838) (lf 8855301933377975222302) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116066455) (lf 1130500272620437512) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783987) (lf 7231916387398939181068) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 11074183301) (lf 3457297) (lf 129752305074196) (lf 11074183301)) (node (lf 15503581351) (lf 1080987066810892384) (lf 15503581351) (lf 15503581351)) (node (lf 8523341879) (lf 7379517380278345973806) (lf 8523341879) (lf 8523341879)) (node (lf 1925283) (lf 1130534358420930582) (lf 1925283) (lf 1925283))) (node (node (lf 1171471) (lf 3359063) (lf 130853024677926) (lf 1171471)) (node (lf 130303739076749) (lf 138548666662936) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535120453701) (lf 8265006136212335362102) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449976939) (lf 936856485035114564) (lf 7449976939) (lf 7449976939))) (node (node (lf 7822122132367603810436) (lf 1008895936929988632) (lf 8781587036667273412678) (lf 7822122132367603810436)) (node (lf 12282388627) (lf 9371900838335818137628) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192781) (lf 131955086458956) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192107241) (lf 82472499068936) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 4093878285) (lf 11677491246) (lf 4093878285) (lf 4093878285)) (node (lf 12416639129) (lf 138549069316126) (lf 12416639129) (lf 12416639129)) (node (lf 1810643) (lf 698139315498287116) (lf 1810643) (lf 1810643)) (node (lf 2007225) (lf 108861046964236) (lf 2007225) (lf 2007225)))) (node (node (node (lf 11208302727) (lf 3162407) (lf 8707745990788493377558) (lf 11208302727)) (node (lf 12416589989) (lf 8855139800492854706200) (lf 12416589989) (lf 12416589989)) (node (lf 4362543153) (lf 8265060175009817395246) (lf 4362543153) (lf 4362543153)) (node (lf 16443580645) (lf 1130534359360454692) (lf 16443580645) (lf 16443580645))) (node (node (lf 3288457225) (lf 3342691) (lf 8707755012281399296048) (lf 3288457225)) (node (lf 91276186993368266130636814) (lf 8264852999531353325596) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 114912455598217) (lf 8855446061760190873654) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507057873069) (lf 1130531063107223622) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 100615582834835) (lf 954848888547205148) (lf 8781713142954398154832) (lf 100615582834835)) (node (lf 134702322573461) (lf 8264916051025648255006) (lf 134702322573461) (lf 134702322573461)) (node (lf 14430150867) (lf 139652204838996) (lf 14430150867) (lf 14430150867)) (node (lf 7986913395) (lf 114358336749576) (lf 7986913395) (lf 7986913395))) (node (node (lf 999903581552459926) (lf 1080971125033140276) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 516139) (lf 7084333445201925619756) (lf 516139) (lf 516139)) (node (lf 6510321741) (lf 1044920335097200652) (lf 6510321741) (lf 6510321741)) (node (lf 16980549869) (lf 90169483231246) (lf 16980549869) (lf 16980549869))))) (node (node (node (node (lf 1335429) (lf 17114734785) (lf 8560226076996030562318) (lf 1335429)) (node (lf 794689) (lf 1135012667535679552) (lf 794689) (lf 794689)) (node (lf 4362575925) (lf 7822284272944942678060) (lf 4362575925) (lf 4362575925)) (node (lf 8523604055) (lf 936833944174329870) (lf 8523604055) (lf 8523604055))) (node (node (lf 1138699) (lf 3277113) (lf 108862657576996) (lf 1138699)) (node (lf 11611234443) (lf 95667712540696) (lf 11611234443) (lf 11611234443)) (node (lf 97926681079912863791333380) (lf 105565196386356) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 828759096714264624) (lf 6912794663) (lf 6912794663))) (node (node (lf 12013723795) (lf 3162487) (lf 108863999754296) (lf 12013723795)) (node (lf 8781505959233624260750) (lf 100066027552796) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344237589254090412032012) (lf 8265096213702441074752) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 69826438324271) (lf 16846323828) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1677910037) (lf 1008895937332641822) (lf 1677910037) (lf 1677910037)) (node (lf 93696104730989123407855654) (lf 7527091324072197799966) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 990909030104334484) (lf 137997836312584) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16443547861) (lf 7231790286609372577804) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 2483134469) (lf 3350935) (lf 7674638249566820237332) (lf 2483134469)) (node (lf 12148056197) (lf 15033172035) (lf 12148056197) (lf 12148056197)) (node (lf 16980091061) (lf 8855392013067104190508) (lf 16980091061) (lf 16980091061)) (node (lf 106994141370981130044981282) (lf 1130531059751780372) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 112710479093899) (lf 3211591) (lf 107763280150566) (lf 112710479093899)) (node (lf 90673421238059478307651596) (lf 8265006119719660945432) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 47833655336967) (lf 138550545711156) (lf 47833655336967) (lf 47833655336967)) (node (lf 1621357445551800420) (lf 1130534360165761072) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 99516339626131) (lf 3408255) (lf 8707800059272789360708) (lf 99516339626131)) (node (lf 12953460911) (lf 8855355975473992138780) (lf 12953460911) (lf 12953460911)) (node (lf 121509793800333) (lf 139651399532616) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856946257) (lf 8707493781512778776584) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 101165338640532) (lf 13087637548) (lf 101165338640532) (lf 101165338640532)) (node (lf 35737953558553) (lf 8265042151815214858270) (lf 35737953558553) (lf 35737953558553)) (node (lf 1108003719927611542) (lf 1130512367248523272) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17114783959) (lf 8560081960708442816524) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1105927) (lf 3375389) (lf 90170020102166) (lf 1105927)) (node (lf 127005875364007) (lf 1144037461594194016) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953575607) (lf 9371765740242601426990) (lf 12953575607) (lf 12953575607)) (node (lf 8929278100447367282850) (lf 792723704772952100) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 96217938911371) (lf 3359067) (lf 7674674293757002055728) (lf 96217938911371)) (node (lf 8707655931444491223180) (lf 9298113859841822457880) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535120453641) (lf 109963377180726) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726059) (lf 1044942876092203076) (lf 15906726059) (lf 15906726059))) (node (node (lf 7822230220957885309060) (lf 774708756574732316) (lf 134153707094086) (lf 7822230220957885309060)) (node (lf 1482805) (lf 9371909845535072895004) (lf 1482805) (lf 1482805)) (node (lf 7583965257) (lf 8265096220299510841420) (lf 7583965257) (lf 7583965257)) (node (lf 16175194321) (lf 91268592222216) (lf 16175194321) (lf 16175194321))) (node (node (lf 846763051944411276) (lf 1080959579020197934) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115288703129) (lf 9298113863140357341214) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827027) (lf 747682759690207244) (lf 1827027) (lf 1827027)) (node (lf 1024123) (lf 8707800028486463782924) (lf 1024123) (lf 1024123)))) (node (node (node (lf 13355835527) (lf 3309863) (lf 8707754997987748134934) (lf 13355835527)) (node (lf 15637880997) (lf 6420178589958019465240) (lf 15637880997) (lf 15637880997)) (node (lf 12953559217) (lf 131953073193006) (lf 12953559217) (lf 12953559217)) (node (lf 15906676933) (lf 1130500274633703462) (lf 15906676933) (lf 15906676933))) (node (node (lf 5436219407) (lf 3260777) (lf 8707800048277673082928) (lf 5436219407)) (node (lf 97318524510351) (lf 6420241642551826022428) (lf 97318524510351) (lf 97318524510351)) (node (lf 936859236700815496) (lf 8265042170506912530496) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 132507057823917) (lf 1130534361642156102) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 118208171548823) (lf 1080949679992627228) (lf 134155988795496) (lf 118208171548823)) (node (lf 134702591025301) (lf 6715398556030482104350) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134419) (lf 139652339056726) (lf 14430134419) (lf 14430134419)) (node (lf 16577880275) (lf 9076734907762302648328) (lf 16577880275) (lf 16577880275))) (node (node (lf 4362330141) (lf 918834390481076278) (lf 4362330141) (lf 4362330141)) (node (lf 1548467) (lf 6715425585324827770924) (lf 1548467) (lf 1548467)) (node (lf 8389369941) (lf 1071941932861472780) (lf 8389369941) (lf 8389369941)) (node (lf 2089087) (lf 7231916388498450808846) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1335431) (lf 2072769) (lf 9076734911060837531662) (lf 1335431)) (node (lf 1368227) (lf 963880284506996808) (lf 1368227) (lf 1368227)) (node (lf 4094074925) (lf 9371810775139363586092) (lf 4094074925) (lf 4094074925)) (node (lf 17114603743) (lf 1071941932995690510) (lf 17114603743) (lf 17114603743))) (node (node (lf 13624254603) (lf 3522875) (lf 130852890460196) (lf 13624254603)) (node (lf 15771984011) (lf 7527082313574408159256) (lf 15771984011) (lf 15771984011)) (node (lf 125907840344261) (lf 8855301945472603127860) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638257831) (lf 1130512369932877872) (lf 15638257831) (lf 15638257831))) (node (node (lf 1220629) (lf 3449251) (lf 114361557975096) (lf 1220629)) (node (lf 62125695688749) (lf 7379562406379015110684) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912724082885) (lf 8855401031261475225664) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507192058031) (lf 1130534363923857512) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3825410071) (lf 1134996726899245086) (lf 3825410071) (lf 3825410071)) (node (lf 100617327796375) (lf 8855256897381701435422) (lf 100617327796375) (lf 100617327796375)) (node (lf 1761367) (lf 1130480481410842632) (lf 1761367) (lf 1761367)) (node (lf 9298262528114529304756) (lf 7674584201973245181964) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 4630814725) (lf 3178761) (lf 9076590799171296296980) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 16912769148) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9298023808193998979228) (lf 9371909854331165917228) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1876163) (lf 1130494776001740822) (lf 1876163) (lf 1876163))) (node (node (lf 112711552835717) (lf 3375437) (lf 8560181054193896308774) (lf 112711552835717)) (node (lf 130303739125901) (lf 109961363914776) (lf 130303739125901) (lf 130303739125901)) (node (lf 118210990497927) (lf 8855446060660679245876) (lf 118210990497927) (lf 118210990497927)) (node (lf 1621357445551784008) (lf 1130538758212337712) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 117108525703317) (lf 3539327) (lf 130855037943876) (lf 117108525703317)) (node (lf 132504104607917) (lf 123155772080156) (lf 132504104607917) (lf 132504104607917)) (node (lf 8707800064226900869260) (lf 9298167929425630068808) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856716849) (lf 8781289765007005958152) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 237595) (lf 1135001675037114412) (lf 237595) (lf 237595)) (node (lf 1405158271937331224) (lf 8265060166213724373022) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 761939) (lf 16845438984) (lf 761939) (lf 761939)) (node (lf 16577650871) (lf 7305739392490930634764) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 4764803079) (lf 3473695) (lf 6789194535126662774806) (lf 4764803079)) (node (lf 11208532105) (lf 6346382606463792283672) (lf 11208532105) (lf 11208532105)) (node (lf 12819292335) (lf 8265006131814288850990) (lf 12819292335) (lf 12819292335)) (node (lf 7047258181) (lf 882795697320525860) (lf 7047258181) (lf 7047258181))) (node (node (lf 95667109314694) (lf 3375457) (lf 9002839867066505691184) (lf 95667109314694)) (node (lf 1433647) (lf 9372026936926361485336) (lf 1433647) (lf 1433647)) (node (lf 57729259970569) (lf 8265060179407863906358) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 1071964473856475204) (lf 1941613) (lf 1941613))) (node (node (lf 47832447000599) (lf 810737553593761820) (lf 8781713137456840015942) (lf 47832447000599)) (node (lf 31339638464533) (lf 9298239962830412316700) (lf 31339638464533) (lf 31339638464533)) (node (lf 132506252353737) (lf 8855401037858544992332) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057856721) (lf 8781442887394336833544) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 8117414155484147122316) (lf 864790088998453300) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12416622745) (lf 9371909846634584522782) (lf 12416622745) (lf 12416622745)) (node (lf 1728715) (lf 828747552983023628) (lf 1728715) (lf 1728715)) (node (lf 2056435) (lf 130851279847436) (lf 2056435) (lf 2056435)))) (node (node (node (lf 7305658333200028598407) (lf 3457325) (lf 8707800033984021921814) (lf 7305658333200028598407)) (node (lf 15637880969) (lf 8264852997332330070040) (lf 15637880969) (lf 15637880969)) (node (lf 565315) (lf 9371900848231422787630) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 1130512369261789222) (lf 15369543845) (lf 15369543845))) (node (node (lf 663565) (lf 3244397) (lf 129754184122416) (lf 663565)) (node (lf 131404458762415) (lf 8264916049926136627228) (lf 131404458762415) (lf 131404458762415)) (node (lf 12175328511995280900106) (lf 7822338327135587500096) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 130307497500845) (lf 13959913552) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 100615985488019) (lf 1144000075715338268) (lf 135255768875116) (lf 100615985488019)) (node (lf 9002857885867424759972) (lf 7895990176750040891422) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308438262509879364) (lf 138554572243056) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2007157) (lf 134149546344456) (lf 2007157) (lf 2007157))) (node (node (lf 6509813785) (lf 1080963977066709046) (lf 6509813785) (lf 6509813785)) (node (lf 1564851) (lf 98967589650476) (lf 1564851) (lf 1564851)) (node (lf 15101305037) (lf 698139315632504846) (lf 15101305037) (lf 15101305037)) (node (lf 14093884496544365527102) (lf 8560081961807954444302) (lf 14093884496544365527102) (lf 14093884496544365527102)))))) (node (node (node (node (node (lf 155655) (lf 9408965512754617893054) (lf 7674674275065304383502) (lf 155655)) (node (lf 6509797401) (lf 12886237248) (lf 6509797401) (lf 6509797401)) (node (lf 1466523) (lf 9297969755648862617644) (lf 1466523) (lf 1466523)) (node (lf 14832803997) (lf 792718756098211854) (lf 14832803997) (lf 14832803997))) (node (node (lf 110511187370119) (lf 3244337) (lf 6789194542823244169252) (lf 110511187370119)) (node (lf 1044936280432230536) (lf 7084324427007554584600) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1630403) (lf 9371954891426951331886) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 1062940781927301158) (lf 7047274567) (lf 7047274567))) (node (node (lf 663601) (lf 3342703) (lf 8781695110963702595632) (lf 663601)) (node (lf 131403384938639) (lf 8264925057125391384604) (lf 131403384938639) (lf 131403384938639)) (node (lf 1679437) (lf 9371864829330008408128) (lf 1679437) (lf 1679437)) (node (lf 9298240007368015970476) (lf 1130537660848177232) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 6715326495144419672198) (lf 864777994370547742) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1499191) (lf 7084360459103108497438) (lf 1499191) (lf 1499191)) (node (lf 117112149942421) (lf 9298167936022699835476) (lf 117112149942421) (lf 117112149942421)) (node (lf 13724936101522781798452) (lf 6493893502061884063756) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 1597587) (lf 1843393) (lf 8781713106670514438158) (lf 1597587)) (node (lf 55528894341157) (lf 1008918473160097859) (lf 55528894341157) (lf 55528894341157)) (node (lf 8389107741) (lf 7896125292435443646508) (lf 8389107741) (lf 8389107741)) (node (lf 1843297) (lf 792714901499109396) (lf 1843297) (lf 1843297))) (node (node (lf 3020005387) (lf 3522881) (lf 96768163708966) (lf 3020005387)) (node (lf 26941055082509) (lf 8264961083723387158552) (lf 26941055082509) (lf 26941055082509)) (node (lf 8412670172896167502018) (lf 8265060178308352278580) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577781927) (lf 1044931880975925296) (lf 16577781927) (lf 16577781927))) (node (node (lf 46732801187861) (lf 3416479) (lf 130854232637496) (lf 46732801187861)) (node (lf 62126769446957) (lf 8855301932278463594524) (lf 62126769446957) (lf 62126769446957)) (node (lf 130305886871693) (lf 9298239982621621616704) (lf 130305886871693) (lf 130305886871693)) (node (lf 9372026984762366017710) (lf 1130537662727225452) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 3825410057) (lf 878297596391964716) (lf 3825410057) (lf 3825410057)) (node (lf 9076653869361651925158) (lf 105563719991326) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 118211661586583) (lf 1130493675550572552) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826975031351) (lf 7674593209172499939340) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 10000375941) (lf 3244303) (lf 114359142055956) (lf 10000375941)) (node (lf 10847144912192639614982) (lf 1080980469741125716) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8523358271) (lf 98967723868206) (lf 8523358271) (lf 8523358271)) (node (lf 1892515) (lf 16845553686) (lf 1892515) (lf 1892515))) (node (node (lf 918828892453707914) (lf 3375445) (lf 8781587019075087368230) (lf 918828892453707914)) (node (lf 130304007577741) (lf 117657945423896) (lf 130304007577741) (lf 130304007577741)) (node (lf 8486466154191170060422) (lf 7527136373262611120182) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1974505) (lf 1130537659237564472) (lf 1974505) (lf 1974505))) (node (node (lf 117108525670533) (lf 10939990040) (lf 9003074065242245660740) (lf 117108525670533)) (node (lf 12282405043) (lf 8265096193911231774748) (lf 12282405043) (lf 12282405043)) (node (lf 53331750395977) (lf 116561923440716) (lf 53331750395977) (lf 53331750395977)) (node (lf 13577312605488510795824) (lf 6124994647185017716744) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1269907) (lf 819750800632234030) (lf 1269907) (lf 1269907)) (node (lf 12953526455) (lf 117658348077086) (lf 12953526455) (lf 12953526455)) (node (lf 680011) (lf 1130537656016338952) (lf 680011) (lf 680011)) (node (lf 2023657) (lf 107761535320076) (lf 2023657) (lf 2023657)))) (node (node (node (lf 4765048839) (lf 3260709) (lf 101165136543766) (lf 4765048839)) (node (lf 12416508041) (lf 7526974227183351070744) (lf 12416508041) (lf 12416508041)) (node (lf 17114325151) (lf 8265042160611307880494) (lf 17114325151) (lf 17114325151)) (node (lf 7852564517) (lf 1062939682415673380) (lf 7852564517) (lf 7852564517))) (node (node (lf 122893) (lf 3162467) (lf 7674737344151785357360) (lf 122893)) (node (lf 61026184060943) (lf 86871887822876) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912455614601) (lf 138550679928886) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129722466349) (lf 1130517868967493702) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 84022336846697872777953286) (lf 918841536836894748) (lf 135253889826896) (lf 84022336846697872777953286)) (node (lf 93091568025198314593337364) (lf 94568603549726) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1080987069898653896) (lf 123159530176596) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132506789224625) (lf 107761266884616) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 105014031999119) (lf 1008905283517022260) (lf 105014031999119) (lf 105014031999119)) (node (lf 516157) (lf 9372026940224896368670) (lf 516157) (lf 516157)) (node (lf 9224371956932425629850) (lf 1130517865075179532) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14020088513050675216444) (lf 82472901722126) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 1106053) (lf 2089185) (lf 8707745986390446866446) (lf 1106053)) (node (lf 532505) (lf 963875884313002048) (lf 532505) (lf 532505)) (node (lf 2056347) (lf 9297978762848117375020) (lf 2056347) (lf 2056347)) (node (lf 1826911) (lf 882790748645785614) (lf 1826911) (lf 1826911))) (node (node (lf 13490004101) (lf 3424567) (lf 101166076067876) (lf 13490004101)) (node (lf 7181017131) (lf 9371720692151699734552) (lf 7181017131) (lf 7181017131)) (node (lf 46734412161093) (lf 7379517383576880857140) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927719) (lf 1130537658029604902) (lf 7449927719) (lf 7449927719))) (node (node (lf 10134659219) (lf 3482023) (lf 7305793459875714990136) (lf 10134659219)) (node (lf 8781442908838841073806) (lf 7084360458003596869660) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 59928820162573) (lf 131954281152576) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826572574827) (lf 15838961772) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7896026205551489900678) (lf 10603749406) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 65424633258023) (lf 8855247890182446678046) (lf 65424633258023) (lf 65424633258023)) (node (lf 134705007206549) (lf 9298240000213807661152) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980549861) (lf 8559928838321111941132) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1409359877) (lf 3195139) (lf 8781388850795878055956) (lf 1409359877)) (node (lf 12148121765) (lf 14362632278) (lf 12148121765) (lf 12148121765)) (node (lf 16980123837) (lf 123156845821996) (lf 16980123837) (lf 16980123837)) (node (lf 123709958095056) (lf 882790749048438804) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 42334217805837) (lf 3293509) (lf 101166210285606) (lf 42334217805837)) (node (lf 90671650296583557193433100) (lf 7527136356769936703512) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8412670172895966150788) (lf 117659824472116) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129454243913) (lf 1130533260654116912) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 86321931657363) (lf 3539325) (lf 9076689904751377694788) (lf 86321931657363)) (node (lf 11879702701) (lf 112160655638556) (lf 11879702701) (lf 11879702701)) (node (lf 130306960662733) (lf 123158724870216) (lf 130306960662733) (lf 130306960662733)) (node (lf 1144045712696983726) (lf 6493884492663606050824) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 101715094446217) (lf 918828892922937388) (lf 101715094446217) (lf 101715094446217)) (node (lf 1515577) (lf 9298023791147809767454) (lf 1515577) (lf 1515577)) (node (lf 1108007568553951430) (lf 1130504670667014152) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577880279) (lf 7305703363693911605260) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 13221666949) (lf 3358995) (lf 130851816718356) (lf 13221666949)) (node (lf 12282290311) (lf 1080987068958376032) (lf 12282290311) (lf 12282290311)) (node (lf 4228243487) (lf 7822239238048180518958) (lf 4228243487) (lf 4228243487)) (node (lf 1990851) (lf 1130537656955863062) (lf 1990851) (lf 1990851))) (node (node (lf 2080497671) (lf 3408215) (lf 134151559610406) (lf 2080497671)) (node (lf 130304812884109) (lf 139648178307096) (lf 130304812884109) (lf 130304812884109)) (node (lf 57729259987013) (lf 8855301946572114755638) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449960491) (lf 1130517868833275972) (lf 7449960491) (lf 7449960491))) (node (node (lf 7822230220957885309074) (lf 1008889885857701912) (lf 127556637229126) (lf 7822230220957885309074)) (node (lf 16308953267) (lf 8265105201110486532124) (lf 16308953267) (lf 16308953267)) (node (lf 6510223437) (lf 138552156323916) (lf 6510223437) (lf 6510223437)) (node (lf 16175194349) (lf 8781325793804024987656) (lf 16175194349) (lf 16175194349))) (node (node (lf 6241361933) (lf 13087653934) (lf 6241361933) (lf 6241361933)) (node (lf 1515703) (lf 139648580960286) (lf 1515703) (lf 1515703)) (node (lf 1810635) (lf 1130484879725854732) (lf 1810635) (lf 1810635)) (node (lf 1908921) (lf 8707754992490189996044) (lf 1908921) (lf 1908921)))) (node (node (node (lf 13355786375) (lf 3211559) (lf 7674737329858134196246) (lf 13355786375)) (node (lf 11879620745) (lf 9297861658262689251352) (lf 11879620745) (lf 11879620745)) (node (lf 11806208975238779568176) (lf 116559910174766) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638241477) (lf 1130537657895387172) (lf 15638241477) (lf 15638241477))) (node (node (lf 5435940873) (lf 3178857) (lf 8781541988576371720240) (lf 5435940873)) (node (lf 91277957880799342247591950) (lf 8855148809891132719132) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 128106595131529) (lf 9298167919530025418806) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127639757) (lf 1062958374113345606) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 118207768879251) (lf 963856087936163868) (lf 9003074071839315427408) (lf 118207768879251)) (node (lf 103916265447573) (lf 8855211861385427648542) (lf 103916265447573) (lf 103916265447573)) (node (lf 16309199059) (lf 123159664394326) (lf 16309199059) (lf 16309199059)) (node (lf 7986896947) (lf 8707800026287440527368) (lf 7986896947) (lf 7986896947))) (node (node (lf 999903581552459918) (lf 1135006073083625524) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 417835) (lf 7895990184446622285868) (lf 417835) (lf 417835)) (node (lf 8389402717) (lf 1130531059214909452) (lf 8389402717) (lf 8389402717)) (node (lf 16980484317) (lf 6494001589552452780046) (lf 16980484317) (lf 16980484317))))) (node (node (node (node (lf 1597573) (lf 17114603713) (lf 8707800029585975410702) (lf 1597573)) (node (lf 303139) (lf 1144019869408149568) (lf 303139) (lf 303139)) (node (lf 4362575917) (lf 8265006130714777223212) (lf 4362575917) (lf 4362575917)) (node (lf 6376054815) (lf 10403037198) (lf 6376054815) (lf 6376054815))) (node (node (lf 1006739467) (lf 3359035) (lf 114360215797796) (lf 1006739467)) (node (lf 15772000427) (lf 8855220865286147522584) (lf 15772000427) (lf 15772000427)) (node (lf 97926681115941660810297348) (lf 7822284277342989189172) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 882802294390292528) (lf 16040927463) (lf 16040927463))) (node (node (lf 14161207443) (lf 3252619) (lf 8560181064089500958776) (lf 14161207443)) (node (lf 1450033) (lf 7822239228152575868956) (lf 1450033) (lf 1450033)) (node (lf 100344827885064449117683724) (lf 8855392024062220468288) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 110621361578709332567834670) (lf 16846340214) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 13745439023113) (lf 1008893184392585246) (lf 13745439023113) (lf 13745439023113)) (node (lf 93696104730989123407855638) (lf 100066161770526) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269653364884) (lf 138004682096667) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443547829) (lf 7674521151578461880332) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 96766955749396) (lf 4630618117)) (node (lf 15369412773) (lf 15033983072) (lf 15369412773) (lf 15369412773)) (node (lf 12684992669) (lf 9371900847131911159852) (lf 12684992669) (lf 12684992669)) (node (lf 1892581) (lf 1130537656821645332) (lf 1892581) (lf 1892581))) (node (node (lf 112711552835723) (lf 3293511) (lf 8707745999584586399782) (lf 112711552835723)) (node (lf 90673421238059478307602444) (lf 8855301930079440338968) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12027736542807803314182) (lf 139650057355316) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13282160193960349040712) (lf 1098975073886666779) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 117108525670547) (lf 3441023) (lf 8781587035567761784900) (lf 117108525670547)) (node (lf 16174686383) (lf 9298077833243826683932) (lf 16174686383) (lf 16174686383)) (node (lf 130305886822541) (lf 8265096218100487585864) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856946225) (lf 8781280757807751200776) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 828746454143238280) (lf 1008900885470511148) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35737953542169) (lf 112160789856286) (lf 35737953542169) (lf 35737953542169)) (node (lf 1108007568553853078) (lf 936833943771676680) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17114783927) (lf 8707655913298387664908) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1006706695) (lf 3391773) (lf 6494001593950499291158) (lf 1006706695)) (node (lf 8486322024707295297670) (lf 1135039058432458864) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953575599) (lf 105564793733166) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 1130500274499485732) (lf 1876069) (lf 1876069))) (node (node (lf 96217938911367) (lf 3391835) (lf 101166881374256) (lf 96217938911367)) (node (lf 8707709976289488486540) (lf 8855446045267516456984) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729259986953) (lf 8265042165009354391606) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943819) (lf 1130531062973005892) (lf 16040943819) (lf 16040943819))) (node (node (lf 1237015) (lf 878296495806578716) (lf 135253218738246) (lf 1237015)) (node (lf 31339638579237) (lf 8855446047466539712540) (lf 31339638579237) (lf 31339638579237)) (node (lf 7584096337) (lf 8855392030659290234956) (lf 7584096337) (lf 7584096337)) (node (lf 16175194289) (lf 7674638242969750470664) (lf 16175194289) (lf 16175194289))) (node (node (lf 990878240020267148) (lf 1080971124630487086) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953526453) (lf 9371900839435329765406) (lf 12953526453) (lf 12953526453)) (node (lf 1827019) (lf 1130494775330652172) (lf 1827019) (lf 1827019)) (node (lf 1040507) (lf 8781587004781436207116) (lf 1040507) (lf 1040507)))) (node (node (node (lf 11208417415) (lf 3326247) (lf 8781541974282720559126) (lf 11208417415)) (node (lf 15637717129) (lf 7084261376612771282968) (lf 15637717129) (lf 15637717129)) (node (lf 12953526449) (lf 138550143057966) (lf 12953526449) (lf 12953526449)) (node (lf 15906676901) (lf 1130504672680280102) (lf 15906676901) (lf 15906676901))) (node (node (lf 106505) (lf 3309929) (lf 8781587024572645507120) (lf 106505)) (node (lf 97318524477583) (lf 7527046286976412385308) (lf 97318524477583) (lf 97318524477583)) (node (lf 1044945627757707400) (lf 9298059838636526469184) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104396091597) (lf 1130537660177088582) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 100615582834823) (lf 1134996726765027356) (lf 135255500439656) (lf 100615582834823)) (node (lf 103915996881045) (lf 7527055295275178770462) (lf 103915996881045) (lf 103915996881045)) (node (lf 8929188018558074372242) (lf 131956428636256) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880243) (lf 127552476479496) (lf 16577880243) (lf 16577880243))) (node (node (lf 6509813789) (lf 12215148598) (lf 6509813789) (lf 6509813789)) (node (lf 1548459) (lf 7084360466799689891884) (lf 1548459) (lf 1548459)) (node (lf 8389369933) (lf 1130534357749841932) (lf 8389369933) (lf 8389369933)) (node (lf 69826975227967) (lf 7305703364793423233038) (lf 69826975227967) (lf 69826975227967))))) (node (node (node (node (lf 1597575) (lf 16980517089) (lf 127552879132686) (lf 1597575)) (node (lf 1400995) (lf 1144024269602144328) (lf 1400995) (lf 1400995)) (node (lf 4094074909) (lf 8265042159511796252716) (lf 4094074909) (lf 4094074909)) (node (lf 15101321375) (lf 1130534357884059662) (lf 15101321375) (lf 15101321375))) (node (node (lf 11476787339) (lf 3350935) (lf 134151425392676) (lf 11476787339)) (node (lf 8633859947400709554314) (lf 98966247473176) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 125908377215173) (lf 9298023803242437673012) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577847527) (lf 936845489918836784) (lf 16577847527) (lf 16577847527))) (node (node (lf 46732801122323) (lf 3187075) (lf 8707800052675719594040) (lf 46732801122323)) (node (lf 4362477615) (lf 7527136358968959959068) (lf 4362477615) (lf 4362477615)) (node (lf 130306155323595) (lf 9371909865326282195008) (lf 130306155323595) (lf 130306155323595)) (node (lf 140203907735727) (lf 1130537662458789992) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 31337759301641) (lf 1134993975838007326) (lf 31337759301641) (lf 31337759301641)) (node (lf 135801968418967) (lf 9297978755151535980574) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426780905495) (lf 698136016694919176) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023543) (lf 90169349013516) (lf 2023543) (lf 2023543)))) (node (node (node (lf 9463472261) (lf 3260681) (lf 101165002326036) (lf 9463472261)) (node (lf 1368103) (lf 16912449603) (lf 1368103) (lf 1368103)) (node (lf 1564735) (lf 8855446056262632734764) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 1130500273559961622) (lf 1876131) (lf 1876131))) (node (node (lf 112711552966797) (lf 3391821) (lf 8707755006783841157158) (lf 112711552966797)) (node (lf 103915728511141) (lf 112160387203096) (lf 103915728511141) (lf 103915728511141)) (node (lf 127008023044231) (lf 9298167918430513791028) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638257865) (lf 1130512370469748792) (lf 15638257865) (lf 15638257865))) (node (node (lf 99516071190661) (lf 702645109250031640) (lf 134153572876356) (lf 99516071190661)) (node (lf 16174817457) (lf 131951865233436) (lf 16174817457) (lf 16174817457)) (node (lf 8707854109071898132620) (lf 9371954905720602493000) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129722695761) (lf 9076437670186895654920) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 253979) (lf 1135001672419401772) (lf 253979) (lf 253979)) (node (lf 1405158271937314840) (lf 8855355976573503766558) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 761931) (lf 1130531058946473992) (lf 761931) (lf 761931)) (node (lf 9372058511608756486326) (lf 7674674273965792755724) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 2617368583) (lf 3490079) (lf 7674638250666331865110) (lf 2617368583)) (node (lf 15637733541) (lf 6420169582758764707864) (lf 15637733541) (lf 15637733541)) (node (lf 12819292319) (lf 8855301942174068244526) (lf 12819292319) (lf 12819292319)) (node (lf 7047258149) (lf 1130512369127571492) (lf 7047258149) (lf 7047258149))) (node (node (lf 95668115988618) (lf 3408225) (lf 9076626843361478115376) (lf 95668115988618)) (node (lf 26941189349415) (lf 9372080980121890029592) (lf 26941189349415) (lf 26941189349415)) (node (lf 57729796874249) (lf 116560447045686) (lf 57729796874249) (lf 57729796874249)) (node (lf 68727060930667) (lf 1130534361507938372) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 47830836371475) (lf 819744752848519196) (lf 127557308317776) (lf 47830836371475)) (node (lf 64325255864357) (lf 6420241643651337650206) (lf 64325255864357) (lf 64325255864357)) (node (lf 123159329734856) (lf 9371909871923351961676) (lf 123159329734856) (lf 123159329734856)) (node (lf 16175177937) (lf 7674674271766769500168) (lf 16175177937) (lf 16175177937))) (node (node (lf 1302559) (lf 918833290969448500) (lf 1302559) (lf 1302559)) (node (lf 12953526425) (lf 8855446048566051340318) (lf 12953526425) (lf 12953526425)) (node (lf 2056403) (lf 882790748511567884) (lf 2056403) (lf 2056403)) (node (lf 2056427) (lf 134149814779916) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1122313) (lf 3506477) (lf 127553416003606) (lf 1122313)) (node (lf 828759099600830600) (lf 8855148807692109463576) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 581699) (lf 8855401021365870575662) (lf 581699) (lf 581699)) (node (lf 9003074085041038983332) (lf 936839992360697894) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5436219405) (lf 3162479) (lf 130853695766576) (lf 5436219405)) (node (lf 131403519221903) (lf 8855211860285916020764) (lf 131403519221903) (lf 131403519221903)) (node (lf 15772262603) (lf 7896125303430559924288) (lf 15772262603) (lf 15772262603)) (node (lf 139104127393965) (lf 16846028880) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 118208171532435) (lf 774708756708950046) (lf 135255903092846) (lf 118208171532435)) (node (lf 9002857885867424759956) (lf 8264925058224903012382) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544200348022960848916) (lf 139654083887216) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 68727329415221) (lf 135249057988616) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 532511) (lf 1135007172595253302) (lf 532511) (lf 532511)) (node (lf 1564843) (lf 7822230229749414133804) (lf 1564843) (lf 1564843)) (node (lf 16980386013) (lf 738675560569667598) (lf 16980386013) (lf 16980386013)) (node (lf 115457101795695841518534718) (lf 8707655914397899292686) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))))) (node (node (node (node (node (lf 548871) (lf 2089213) (lf 101164599672846) (lf 548871)) (node (lf 532509) (lf 12885450816) (lf 532509) (lf 532509)) (node (lf 2056371) (lf 9371756731943835041836) (lf 2056371) (lf 2056371)) (node (lf 16980353229) (lf 1130500273023090702) (lf 16980353229) (lf 16980353229))) (node (node (lf 13490004103) (lf 3391797) (lf 7674638258362913259556) (lf 13490004103)) (node (lf 1044936280432214152) (lf 94568200896536) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1663171) (lf 9298239972726016966702) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 1130533259983028262) (lf 7047274535) (lf 7047274535))) (node (node (lf 10035389090457404407816) (lf 3375473) (lf 8781713125362212110384) (lf 10035389090457404407816)) (node (lf 131404458745999) (lf 8855220867485170778140) (lf 131404458745999) (lf 131404458745999)) (node (lf 59928551710789) (lf 116561118134336) (lf 59928551710789) (lf 59928551710789)) (node (lf 9298226494919463764140) (lf 1130538760359821392) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7895918115861830975622) (lf 918823944785068062) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339772698647) (lf 7527082316872943042590) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470319253) (lf 9371954912317672259668) (lf 134704470319253) (lf 134704470319253)) (node (lf 16980549875) (lf 7231763265011608305676) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 7158066364012550996100) (lf 16175079617) (lf 6789077440436839301140) (lf 7158066364012550996100)) (node (lf 10773348927599370608674) (lf 1135019264605519939) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12953559221) (lf 8265060173910305767468) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457348688) (lf 792718756500865044) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 3020136461) (lf 3547567) (lf 8707655927592038826022) (lf 3020136461)) (node (lf 59926672416805) (lf 8855256894083166552088) (lf 59926672416805) (lf 59926672416805)) (node (lf 7822338331541218279556) (lf 8855355988668131672116) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15503777959) (lf 1130531061630828592) (lf 15503777959) (lf 15503777959))) (node (node (lf 83417800140907063963435012) (lf 3441021) (lf 8781713129760258621496) (lf 83417800140907063963435012)) (node (lf 7583703085) (lf 9298023790048298139676) (lf 7583703085) (lf 7583703085)) (node (lf 121510062301381) (lf 9372026958916594040896) (lf 121510062301381) (lf 121510062301381)) (node (lf 1080995317913796782) (lf 1130537662861443182) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 84122774184073) (lf 810742501865848876) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653869361651925142) (lf 7822284265248361283614) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164759) (lf 1130494775062216712) (lf 135804116164759) (lf 135804116164759)) (node (lf 13798732086116386390070) (lf 91268860657676) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 11074117765) (lf 3375377) (lf 8707800032884510294036) (lf 11074117765)) (node (lf 12282355879) (lf 1135023662652096579) (lf 12282355879) (lf 12282355879)) (node (lf 4228309039) (lf 8264952088618760306734) (lf 4228309039) (lf 4228309039)) (node (lf 1990891) (lf 1130531059885998102) (lf 1990891) (lf 1990891))) (node (node (lf 7527046286980775231620) (lf 3391829) (lf 127554489745446) (lf 7527046286980775231620)) (node (lf 103915460010125) (lf 123155503644696) (lf 103915460010125) (lf 103915460010125)) (node (lf 1035945575395639430) (lf 105565330604086) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175145161) (lf 1130538758749208632) (lf 16175145161) (lf 16175145161))) (node (node (lf 117110136348821) (lf 10201096216) (lf 114362497499206) (lf 117110136348821)) (node (lf 12148170899) (lf 8855392004271011168284) (lf 12148170899) (lf 12148170899)) (node (lf 62127843418185) (lf 117661435084876) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488242360368) (lf 6789077433839769534472) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1269899) (lf 900827139535339566) (lf 1269899) (lf 1269899)) (node (lf 106115288719513) (lf 123155906297886) (lf 106115288719513) (lf 106115288719513)) (node (lf 104576584825608356753915930) (lf 1130538755527983112) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2023609) (lf 8707745985290935238668) (lf 2023609) (lf 2023609)))) (node (node (node (lf 9597689991) (lf 3309861) (lf 8781478923887937257494) (lf 9597689991)) (node (lf 15637880999) (lf 85772107743256) (lf 15637880999) (lf 15637880999)) (node (lf 9371810785588483047582) (lf 9371846805035894243374) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6778560549) (lf 1130533259848810532) (lf 6778560549) (lf 6778560549))) (node (node (lf 3288457229) (lf 3195235) (lf 108863462883376) (lf 3288457229)) (node (lf 61026049810471) (lf 7822131141761518780444) (lf 61026049810471) (lf 61026049810471)) (node (lf 128106595147913) (lf 139650191573046) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792233005) (lf 13288824902) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 84023517546404981246148614) (lf 10940022812) (lf 8707908152260916215888) (lf 84023517546404981246148614)) (node (lf 101716973740181) (lf 7822194193255813709854) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728595) (lf 131955623329876) (lf 1728595) (lf 1728595)) (node (lf 16174948529) (lf 8707745983091911983112) (lf 16174948529) (lf 16174948529))) (node (node (lf 855771350710796430) (lf 1008905279020490804) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 499755) (lf 9372080983420424912926) (lf 499755) (lf 499755)) (node (lf 1810525) (lf 10403020812) (lf 1810525) (lf 1810525)) (node (lf 14020088513050138345532) (lf 6493992582353198022670) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 1138821) (lf 2089153) (lf 108861181181966) (lf 1138821)) (node (lf 794649) (lf 1008911880586788928) (lf 794649) (lf 794649)) (node (lf 9224227824150015983770) (lf 7527136367765052981292) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510338135) (lf 891797947900542990) (lf 6510338135) (lf 6510338135))) (node (node (lf 13490135177) (lf 3178809) (lf 7305793448880598712356) (lf 13490135177)) (node (lf 7181033515) (lf 6641611576436974796824) (lf 7181033515) (lf 7181033515)) (node (lf 42336097181701) (lf 8264961099116549947444) (lf 42336097181701) (lf 42336097181701)) (node (lf 7986798663) (lf 1130538757541249062) (lf 7986798663) (lf 7986798663))) (node (node (lf 12013707411) (lf 3195253) (lf 107764488110136) (lf 12013707411)) (node (lf 8781505959783715651726) (lf 98966515908636) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928551661581) (lf 138551351017536) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856929839) (lf 16846258284) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 7896026205551422750854) (lf 954849988058832926) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 65425170161703) (lf 9371756724247253647390) (lf 65425170161703) (lf 65425170161703)) (node (lf 134704470204565) (lf 9372026976508780085344) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980549845) (lf 8707502790911056789516) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 2483101701) (lf 3219847) (lf 6494001592850987663380) (lf 2483101701)) (node (lf 11611185285) (lf 14362001475) (lf 11611185285) (lf 11611185285)) (node (lf 12685058221) (lf 138550008840236) (lf 12685058221) (lf 12685058221)) (node (lf 843877) (lf 10403086356) (lf 843877) (lf 843877))) (node (node (lf 81000834017453136196747268) (lf 3342661) (lf 7305793449980110340134) (lf 81000834017453136196747268)) (node (lf 90673421238059478307651620) (lf 105563317338136) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1630279) (lf 123157382692916) (lf 1630279) (lf 1630279)) (node (lf 62129454227529) (lf 1071953475719790619) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 99516071190675) (lf 3359103) (lf 114362363281476) (lf 99516071190675)) (node (lf 106114751783085) (lf 7896125283639350624284) (lf 106114751783085) (lf 106114751783085)) (node (lf 130306155323533) (lf 131954818023496) (lf 130306155323533) (lf 130306155323533)) (node (lf 1974385) (lf 7674476113383164837896) (lf 1974385) (lf 1974385))) (node (node (lf 828746454143238280) (lf 918841537910636588) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35737953558581) (lf 9371810767442782191646) (lf 35737953558581) (lf 35737953558581)) (node (lf 999917328870719638) (lf 882790748243132424) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577880247) (lf 7674638245168773726220) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 13221798021) (lf 3277077) (lf 134150351650836) (lf 13221798021)) (node (lf 15503646887) (lf 1135030262339436640) (lf 15503646887) (lf 15503646887)) (node (lf 8523341871) (lf 8264961095818015064110) (lf 8523341871) (lf 8523341871)) (node (lf 1990819) (lf 1130538756467507222) (lf 1990819) (lf 1990819))) (node (node (lf 3154370575) (lf 3424599) (lf 135251071254566) (lf 3154370575)) (node (lf 6936768500368374268044) (lf 8265096191712208519192) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 40136939708425) (lf 9298023804341949300790) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960235) (lf 13154607172) (lf 16040960235) (lf 16040960235))) (node (node (lf 7822230218758660702340) (lf 734173611149213724) (lf 129755660517446) (lf 7822230218758660702340)) (node (lf 16308920467) (lf 8855401011470265925660) (lf 16308920467) (lf 16308920467)) (node (lf 7583965261) (lf 139651667968076) (lf 7583965261) (lf 7583965261)) (node (lf 132507192107217) (lf 90169080578056) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 85837127663780156267462668) (lf 1008901980485435427) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12416639129) (lf 8265096195010743402526) (lf 12416639129) (lf 12416639129)) (node (lf 2056413) (lf 738675560435449868) (lf 2056413) (lf 2056413)) (node (lf 135256306679992) (lf 114358605185036) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 10134610055) (lf 3227943) (lf 108861718052886) (lf 10134610055)) (node (lf 15637815461) (lf 9371648634557661675544) (lf 15637815461) (lf 15637815461)) (node (lf 12953575609) (lf 117659421818926) (lf 12953575609) (lf 12953575609)) (node (lf 15638241445) (lf 1130538757407031332) (lf 15638241445) (lf 15638241445))) (node (node (lf 401423) (lf 3211625) (lf 114361021104176) (lf 401423)) (node (lf 91277957943850287122169870) (lf 9297870667660967264284) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128107132035209) (lf 9371954895824997842998) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104127639725) (lf 1130533262130511942) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 87421443301511) (lf 1008895937198424092) (lf 129757942218856) (lf 87421443301511)) (node (lf 101716973625493) (lf 9297933719155262193694) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916691) (lf 131955757547606) (lf 14295916691) (lf 14295916691)) (node (lf 16443662547) (lf 8781587002582412951560) (lf 16443662547) (lf 16443662547))) (node (node (lf 8191210140077751713934) (lf 1144013272338382900) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 94905178124558540946620442) (lf 8264925065921484406828) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321693) (lf 1062934733606715404) (lf 6510321693) (lf 6510321693)) (node (lf 16980484285) (lf 7674593210272011567118) (lf 16980484285) (lf 16980484285))))) (node (node (node (node (lf 1138823) (lf 2072817) (lf 8781587005880947834894) (lf 1138823)) (node (lf 319523) (lf 13422362691) (lf 319523) (lf 319523)) (node (lf 4362575901) (lf 8855301941074556616748) (lf 4362575901) (lf 4362575901)) (node (lf 8523603999) (lf 16845488142) (lf 8523603999) (lf 8523603999))) (node (node (lf 9597722763) (lf 3391803) (lf 127554355527716) (lf 9597722763)) (node (lf 11745452171) (lf 9371729699350954491928) (lf 11745452171) (lf 11745452171)) (node (lf 97926681115943859833552900) (lf 7896071253637961613364) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577798375) (lf 1130511270421233712) (lf 16577798375) (lf 16577798375))) (node (node (lf 14161436819) (lf 3277175) (lf 8707755016679445807160) (lf 14161436819)) (node (lf 35737416622125) (lf 8264961085922410414108) (lf 35737416622125) (lf 35737416622125)) (node (lf 100344827939109294114947084) (lf 9298113881832055013440) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13503521126143666995246) (lf 1062977065811017832) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 31337759301653) (lf 1080953531370700830) (lf 31337759301653) (lf 31337759301653)) (node (lf 101717107957911) (lf 7822239229252087496734) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098995421161226388) (lf 138005084799003) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16443416757) (lf 82472767504396) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 2483200005) (lf 3482023) (lf 8707655917696434176020) (lf 2483200005)) (node (lf 99517413499013) (lf 16107462768) (lf 99517413499013) (lf 99517413499013)) (node (lf 16980091053) (lf 8265105209906579554348) (lf 16980091053) (lf 16980091053)) (node (lf 1925349) (lf 1130538756333289492) (lf 1925349) (lf 1925349))) (node (node (lf 95118293049477) (lf 3342663) (lf 7674737338654227218470) (lf 95118293049477)) (node (lf 97318390292645) (lf 9298023787849274884120) (lf 97318390292645) (lf 97318390292645)) (node (lf 98531217821732469624815622) (lf 8265096207105371308084) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1621353597059760200) (lf 1130537658700693552) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 86321931657349) (lf 3473791) (lf 127556503011396) (lf 86321931657349)) (node (lf 12953460909) (lf 116558702215196) (lf 12953460909) (lf 12953460909)) (node (lf 8707854109071898132676) (lf 8265105225299742343240) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856913489) (lf 78074452492296) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 101165338640520) (lf 1080958479508570156) (lf 101165338640520) (lf 101165338640520)) (node (lf 1405158271937331252) (lf 7822338308443889827870) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 9076798001593970114710) (lf 1130517864806744072) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 8781442889593360089100) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1543577607) (lf 3359007) (lf 7305658333195195957270) (lf 1543577607)) (node (lf 11879637157) (lf 1144052854756982908) (lf 11879637157) (lf 11879637157)) (node (lf 12953575583) (lf 7822284274044454305838) (lf 12953575583) (lf 12953575583)) (node (lf 7315726437) (lf 828752501791981604) (lf 7315726437) (lf 7315726437))) (node (node (lf 783713206178758790) (lf 3490139) (lf 8707691961886615994416) (lf 783713206178758790)) (node (lf 8707709974640019669132) (lf 9298167903037351002136) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729796874309) (lf 8855337975369133785142) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943787) (lf 1062957274601717828) (lf 16040943787) (lf 16040943787))) (node (node (lf 47830433718291) (lf 783715955829489692) (lf 8707908146763358076998) (lf 47830433718291)) (node (lf 64325255864371) (lf 9298167905236374257692) (lf 64325255864371) (lf 64325255864371)) (node (lf 123709085556937) (lf 9298113888429124780108) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507191877809) (lf 96766150443016) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 990895282651873428) (lf 1135002774548742190) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12416622745) (lf 8265105202209998159902) (lf 12416622745) (lf 12416622745)) (node (lf 2056415) (lf 792718755963994124) (lf 2056415) (lf 2056415)) (node (lf 2072827) (lf 127552744914956) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13355901063) (lf 3375405) (lf 114359276273686) (lf 13355901063)) (node (lf 12416589961) (lf 7526983234382605828120) (lf 12416589961) (lf 12416589961)) (node (lf 869299194305118384) (lf 8265096203806836424750) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16443547845) (lf 882796796832153638) (lf 16443547845) (lf 16443547845))) (node (node (lf 3288440841) (lf 3342697) (lf 9076734929752535203888) (lf 3288440841)) (node (lf 131403519221927) (lf 94568469331996) (lf 131403519221927) (lf 131403519221927)) (node (lf 1044949476249747592) (lf 9371846814931498893376) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 132507057627309) (lf 1130538759688732742) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 118207768879239) (lf 1134992876326379548) (lf 130857722298476) (lf 118207768879239)) (node (lf 134702322458773) (lf 95668115193886) (lf 134702322458773) (lf 134702322458773)) (node (lf 1744981) (lf 138553498501216) (lf 1744981) (lf 1744981)) (node (lf 16309182643) (lf 129751499767816) (lf 16309182643) (lf 16309182643))) (node (node (lf 253977) (lf 12214362166) (lf 253977) (lf 253977)) (node (lf 1548443) (lf 7379508371979579588652) (lf 1548443) (lf 1548443)) (node (lf 8389369885) (lf 1130537656284774412) (lf 8389369885) (lf 8389369885)) (node (lf 14093884496544902529086) (lf 7674638246268285353998) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 1204363) (lf 16980517057) (lf 129751902421006) (lf 1204363)) (node (lf 1466531) (lf 13690830915) (lf 1466531) (lf 1466531)) (node (lf 8389107765) (lf 9371846803936382615596) (lf 8389107765) (lf 8389107765)) (node (lf 17114587351) (lf 1130538755930636302) (lf 17114587351) (lf 17114587351))) (node (node (lf 13624270987) (lf 3375425) (lf 135250937036836) (lf 13624270987)) (node (lf 1417261) (lf 8264952076524132401176) (lf 1417261) (lf 1417261)) (node (lf 117111478853765) (lf 9371810779537410097204) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911047) (lf 1130517867491098672) (lf 16040911047) (lf 16040911047))) (node (node (lf 29139004497941) (lf 3219847) (lf 8781587028970692018232) (lf 29139004497941)) (node (lf 62126769446959) (lf 105563585773596) (lf 62126769446959) (lf 62126769446959)) (node (lf 114912724082829) (lf 8855446067257749012544) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203773485231) (lf 1130538761970434152) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1677893641) (lf 1144003926154002462) (lf 1677893641) (lf 1677893641)) (node (lf 105015642742935) (lf 9371765731446508404766) (lf 105015642742935) (lf 105015642742935)) (node (lf 12617996332616565440534) (lf 1130481580922486792) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 69826975260759) (lf 8707601870102859120652) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 10000343173) (lf 3293449) (lf 8707691946493453205524) (lf 10000343173)) (node (lf 30239724199943) (lf 17046986878) (lf 30239724199943) (lf 30239724199943)) (node (lf 4362592311) (lf 9298167914032467279916) (lf 4362592311) (lf 4362592311)) (node (lf 1925351) (lf 1130511268676403222) (lf 1925351) (lf 1925351))) (node (node (lf 774704907278172292) (lf 3440973) (lf 8781541983078813581350) (lf 774704907278172292)) (node (lf 97318390243469) (lf 7822338305145354944536) (lf 97318390243469) (lf 97318390243469)) (node (lf 1035945575462789314) (lf 9371954894725486215220) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1908967) (lf 1130517868027969592) (lf 1908967) (lf 1908967))) (node (node (lf 117108257235077) (lf 734173610880778264) (lf 135253084520516) (lf 117108257235077)) (node (lf 1080969475564880044) (lf 138548935098396) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 8707854107422429315212) (lf 9298239987019668127816) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722695729) (lf 6789068426640514777096) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 221203) (lf 1135014320024813612) (lf 221203) (lf 221203)) (node (lf 106115288719541) (lf 9298077834343338311710) (lf 106115288719541) (lf 106115288719541)) (node (lf 761883) (lf 1062934733338279944) (lf 761883) (lf 761883)) (node (lf 2023669) (lf 101164465455116) (lf 2023669) (lf 2023669)))) (node (node (node (lf 4764852231) (lf 3178789) (lf 96767089967126) (lf 4764852231)) (node (lf 12416589991) (lf 6641530511643681980440) (lf 12416589991) (lf 12416589991)) (node (lf 17114325175) (lf 9298023799943902789678) (lf 17114325175) (lf 17114325175)) (node (lf 7315693637) (lf 11007123492) (lf 7315693637) (lf 7315693637))) (node (node (lf 95668115988614) (lf 3473761) (lf 7674728336952530599984) (lf 95668115988614)) (node (lf 61026184060971) (lf 6346391615862070296604) (lf 61026184060971) (lf 61026184060971)) (node (lf 114912455614661) (lf 117659958689846) (lf 114912455614661) (lf 114912455614661)) (node (lf 68726792478765) (lf 1130537660042870852) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 47830836371463) (lf 819740898585133084) (lf 129756331606096) (lf 47830836371463)) (node (lf 64325255864341) (lf 6715389548831227346974) (lf 64325255864341) (lf 64325255864341)) (node (lf 131955422757064) (lf 8855446073854818779212) (lf 131955422757064) (lf 131955422757064)) (node (lf 16175177905) (lf 101164197019656) (lf 16175177905) (lf 16175177905))) (node (node (lf 2080563215) (lf 918833285130903604) (lf 2080563215) (lf 2080563215)) (node (lf 1581241) (lf 9298167906335885885470) (lf 1581241) (lf 1581241)) (node (lf 1728667) (lf 891797947766325260) (lf 1728667) (lf 1728667)) (node (lf 2072701) (lf 135249326424076) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4899151881) (lf 3359023) (lf 129752439291926) (lf 4899151881)) (node (lf 1044936280432230564) (lf 9297870665461944008728) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 614467) (lf 9371909855430677545006) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 1130517866820010022) (lf 1892455) (lf 1892455))) (node (node (lf 401417) (lf 3211631) (lf 134152230699056) (lf 401417)) (node (lf 96218744414351) (lf 9297933718055750565916) (lf 96218744414351) (lf 96218744414351)) (node (lf 13758980235) (lf 8265060184905422045248) (lf 13758980235) (lf 13758980235)) (node (lf 9298240007368016167116) (lf 1130533262801600592) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 100615985488007) (lf 783715955963707422) (lf 8781713156148537688168) (lf 100615985488007)) (node (lf 9002839869819446395028) (lf 8855220868584682405918) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12544308438262509879316) (lf 139654889193596) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 68727329300533) (lf 8707908112678497615880) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 794655) (lf 1144014371850010678) (lf 794655) (lf 794655)) (node (lf 1564827) (lf 7896017206044386557996) (lf 1564827) (lf 1564827)) (node (lf 15101304989) (lf 1130493675953225742) (lf 15101304989) (lf 15101304989)) (node (lf 17114783983) (lf 8781442890692871716878) (lf 17114783983) (lf 17114783983)))))))
set_option maxRecDepth 524288 in
private def p30782 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x80c55b4307841a081c536430384e24abc32284eb0906021c04682cf08160a4c14892a9254e035c16642b98992023c046808709d613b427082bb0e9a19cc241857709321bfc3ef87ef05721a7418182cf0f060a4c14880da860713b413887ce859b3e1480880ef01ca3eba15cc7ef0fda1f5c3a68809059a086411682b90ca615b4960859523de0524087840f10061c94230845524ca054a166d2af059e100c1fe821d2586194c2b7927b0ef10aee3a68673090614d416582cd057612b437f87df0fae1fac3f68fe91006400c39283070605400e2bb86450f06025c0608027026a460a7f4c6890aee3fa48eb840f0f064b1c487c09701811a260e381c101810c0e24184ad0aee1e0c4018725060609fc3e392cb01e204144878ffb20061a247fa52cba022400607790ee9fd3475c2078653069e0d243bb92c7029216523c1c67f0d3a243c87780ef1fd2404c80d87832031243e07881051fce3fec80190010f0719943b586b70f0623bc48f890ea593025c06c4f8581e203ec0828f84a58f02c48c1810f004d49ee3ff877524f61c92962c7ff0e454b0e10e8293004d4b062ef8405237a1ffc3bc480990121c8a95fc38904894af622a8476a577006c32952b98d264ade23e84b4a56b0bec4018724a56711f403284b69223240c48852b1868a103a957c3f708120b3a956c21b0d42194a955c72910754aa640080dea54f17942de811500d2009c14992a584e20b3a442c91511094a8e35a824325431ca4476529f8032007c06c4ec585220c2271acec506b638d294ec57b124e232648d88c8a3331f4c8cc529b8eee103a94cc6530fb61dcc2f2529796aa07c45ee52958fa610948cc529387de227c4988894a5231104236528f88321f8a946c5ed0fc1124e23d84929f2700cc01d8f92a517217c944c91d11614a1e10a8228a50b081c1018ab48fc71f4c3f14fd181f204147e8528380d20242940c0f5020203fc7d75027833e06640d29026a4ff0c2439347e18fa61f8293cc7db24f149f623d865b09ae124a93dc291081d49e63b785e4a4ef0d6c32e8037045549d610b8061070e090c939c3b9111f21ac48e888ea4e30a4404e80d6a4df04340a5526d8b7a119423080de818b031400780c8a35711748d5526b88461b9c3f345bd838607aa28cc291065e0c3a28ac5150b7a1462934c5e90c4d499e2fa86e123314996107820903fe29620a9c15314d2081c559415384060834591414d829a00440a9482f809a129a416c00b105e20b2931c6d50a05498604d851f0185131e03b84c6a4bf464c46d51e1865e478292ec18b012e079a263c4850b561a8c263525b88c6201292cc66d0949495e39c86810d71495632e82288b131d5c06f45838b0616242f25253869a103a928c04d029d224691b8890a49f007c0c3524d923a23b2925c29f067d48b60e0922ca49304340c548058fb22012923c8f31127240c4495245890608640278026a48715ac2f252418ce614c4256523f8a521d842af48fd923a23f291ece1d1c36179291dd23711dd48e633d804f095148de48f8860a46b138c919c699245148c6087840e90d323dc1148833906621a2050c1c7014148be04f80d8a45b17941fc81daa45712142605229890a130a913c6a706154876242921ca44b08bc01352238bee17bc61f52218d9e1c8a90fc7d904aa1a843528804a43b1a9c261521b8436095290cc10d0309485e2ab862ca30f17fc8c35215886a075a909c145242304d4013520f826204fc01341d78c0a075a906c6010b25482e24284c6a4130f74214833708ed481e24286a7098d48160e091fca407086c35382549087245442151fb838247ea427c903109d23ee48a88faa40317ec29c48ab923e22aa465c931119547fe492887891a3248c46e48cf91c6234241ac835119d47d60e091f4a3fb18248fdc42b03b122b645688d910cd47e636484f8a31318248c451f782e606da8fac60b23dd47ce455891f11dd47c60e181c701b147be21c81d8a3db1b3c38051eb8666477a8f4c90b0e892226444891b124d479e34e8722a3cb0a4418551bd8c82191c391492f8c6a18dc391490b925e24c44834837906e242a210c4212379478e8c98920a3c310a423b51df87ba11da8eec3d32319476e2018312a3b302e40ec51d7843a087c20751d58226009a8e9c29105a922a6435891d1151474627f85e4a39f1f5c21b86fd0fe146be21f91ae90ab249442a51cda36e11b28e5c22d085e0b3a8e4c0d503d9471e08a81ea910f249444351c5890e12242f251c38ad216828e0d1970e9146fe37182b2a37b17dc37187e6a3770d148dcc291085e103a8dbc923114146d61068abaa36710c409c918294c708341038a62a36307640ea8431029d46be1a18394a35b05040dc51ab838605c40f548e58cee12aa395c85f0e53247443540df8e5218fc39540dd81ba005c06f48a5927611b441cc839114920ae41588e50c65468e8d187faa3530f2c8d3c083234b05d40db51a3926e22064868880a3430bbc483887f926221fa8cfc10d004d46760e181eca33715ac2ca51998e8a1f9c8cbc90912472494491519580ce036242bc93110ad217649c88e310b9464e498892ea32311dc1f983a4a31f0f448c6c42708ed462e21782d0a313070405e9187886a07628c2cfd31f5e1cd47ea41d7838204ec0eb51838382075a8c0c08f0371) (ReplayFast.packedGroup 6 0x4b3e24180210166200c3e792cd0cf608ec256814706f94b3653287c704fd4b2e04b80daa58f025c06b52b583a213b42758483010e023404792b50ce614d425680c3019218140108097090614845599271255d4ad6290815314d22acc0e192b50b9214cc0f692c1812e030a95ac48324e2070c2909183255e025c06180270936148c0878531081e188c06d830102660bfc3b4823b105209fc3e587f0a55f070c0f381ed0c42475c2419183021a009c0c580b301320f34401840f073a1f3a953d25d24f7471c56352718382173c2eb918303d607b40868097004d49761099211841e2aba8e3c20d1a153fa605f82b9003e071c92e4ad58bae103a183d0f321ea1cc487841d1860e0cdc21481d1155b115c2904a7b924a24ca52eca5d15aa29ae1048a6a94bb080c1078b548a63070c8e385e48a3304d429841d194ba0c1c2148337011a023c15c81d10a31246e48d8ad503fe29f248dc1f7041e2f7228cd1890382120c0e981d90b164904256867b05b1074604683070852023c52e82b92312200c0e884ed010e29ec0588519066e021c938891b01ad146621483370a320f7c3e7847704fe114c53ac21b14cb1a9412a4a5d904a0c1a48dc45523c20994185451988aa1462237c73b01e21cdc7fd446788ce03c40828ffe88cf43d40779016860f023c183843508ce2abc1018b1e88cf08341c0c20714cd0c1e275846f03a213b42418087011a023c18385c90bae176430d861d156e076496491891006119c8eb92af258e19cc2078a5d0fe20a443b4891b041a07f41c08a73064229f2233c08d010e023c27581d108de0c1c2e48ab70bb2076453d918910061874964861b0bae13b41fe8a5d05a219cc957821b04fe0c341e6846694bb0c541968339058a1fc41c0891b923607dc5d2491b94ea2ad45568a9115721c442a780cf202d0e0610681fd14fe29cc5408a7d14ee1f4c20c8fe8860f120c31685d10bfe17e42fd85fd25521e0c92083070cee19ec3e992a7062a0cb419c882703da07a41fd846524de0e0448d820d040e10645328a6f1f0a29ac52e871124cd246e3e9921104061fb458e8b01164a2c345948711123548463e98a61156a2ab45488ab9084a3fa6388854f24cd209e06d8293012e0b5a237c483010e02340478153156607048c48435104e17242379241095a19ec90882d71fd20ff40f65211811a120c04781532312021c413846f095a19ec92085c9086a070455980b124220b441fe829124f548460478087011a054c05888270b92182c0e08ab3065a0ce406d81ed08ca20a248dc41f24cd209e0a984352312200c0e08a691566120c0ec918314f602c40138135021a12b4339891b03d60ff4200846505a21fc4413491b82a610d48c18a69038207640588027021a2acc90883fd0522246a908c153086a175c3f88ab30c460b44413c339105107462758483010e023404781d10c9618dc41392af02a607048c48435095a18140ec918301624842957c483255218b455b85d9231210d48c380b12306484425652a989064aa2413c1d10d9e1b5c043808d011e0cdc21482d105aa09c423b845508ae29ec41382b8a55317e42fd84ac94f702c49544a6994d2084c107894094d3283c106894a9237036c0f342b9a4ca29a20e8c1d1066e10a415c83fd0a41209e40a882701bd229e49d889b87de229c44d4395872a24d4446c91b1119200e2418677095a18142c7918285730744214833705720b44138880294d34abc53481f114f54abe0fb820315d5200e214847708aa200c41180dea55319ec2419189095a400c298c6052305074615c84eb0906021c046808f03a22adc0e09189086a460c0ec80b10a62400c168832d06724aa49638027026a12b431a92b50e4a1f6420752a98c8a4ad439287d923ad400e241867b248a04d42564531956e10d40e081d90162460c8c4848308164b0c1488135022212b431a853095672004559821303fe29d2559c80114f607f4559480183ee083c1068ba88a6314c4400872c8a63140c2f241d1857213b4241808d011e11bc29884ad0c6a19dc80181d123de054a953c2d105b20a4c06051ef9042203439141d1811a120c047846f0a6212b433d863d0cee18d42e885c90b9613842768087086a0b4416c840325860a440e8811923de1f1c201811905220a4c1fe85ad079a063493dc0db03d92b5e23e915d21821adc03284b591da4a2425a4acfa4f64a9c1098ad7153e1e0456752a7955a1534559527b841e08346898c990f0234828f7c27f04aa0e843e75003865a0ce413b87250ffe1f3a7f4c5d10b920b5c1fe92c324e207ac08681d29f0b29942a78a6a8fdb080c1068b250a9e2c72298d1890bf6054a237c6050bf2054a15cc4eb011e19cc3a682b9066e0b1416183030fda14c437f4303956e0aee0e081d885731d3433984e109da13ac043808d011e132415d82b90fd61bfc24c91890a622adc21483df08ee0ff423791cb0c821e6a15cc08f011a13ac3a6867309060ae4256924123122adc214830308de14861ef847688df200c22a87248607023c275808d09060ae49208673095a462455b85210992021c27684e105761d3434e830308de1f3a181c429060611da55bc7831012054e0a98a598426083c1048a609013187431647838f0608340fe820714b11e0e3c18a6103e229d23c1c1f704062b82183c307164e)) (q (ReplayFast.packedGroup 6 0x85c348839104894b4610b869304894b3e1708242a59b0b6c070505188ca188c2de48f791ee21d2459c8ab1165059610b819b070e05948288244a56b236443952af8baa14da955c6470e494aa632b86b6a4f74a2447645b585c6090a2d9c5b30ba616d293bc079243949c62b585b091cb120c472524780ae059c0018080a0db0e4483648f7913a23dc35951ef8d1e167425b51d59006016c47a91c7810220fe46c883e87571a8c03684c487530ea41fd83aaa34700f49605185842a49da836c21720d942de10b8389048a4a8435c4845922a2112843c011001a061283cc21704864aac040506d8d0e018412244bf890a12fa82cc2170212065c1c3824502ce41464388851920621421c1c07309850dfe1c183f306fd404e2fc8fd18c3218b27dbc1730c4216c27c2c13b0c0a165255bc18d193a108c5fa418d8832104c20a8c048313063400c8188954704340a449419f663ebc39b8fb690f717e43164709803e02cc8d847058e1218dc38248698fa617d4055926b0dce0acc181c92903d7243443d41d983aa04348d841d19592153c55e40c9811a023c27581d103b2032413b830308e607aa181c303254d200e34286b68fdf1efc2ca47ed85120bba237c20f238d0326064808f03b20c0c237449b8cf608ea237c08f254d119e2c285e4860710ac1818a6704122b1a181c203041e2cea12ac097017d032641281d903a213ac046808f019207ae7e683f107e6202430e85ff0bf217f495485bd087619dc33d926f06fd03260ec81d109da13ac043808d011e099413887ed01921cbc0f582cd07ee0fd41f88783087217fc40680dd01b20c2c00f892f23621264384825521de03e47e8873f1fa507ae1fa83f115460c240f5886903db0fdc1f8861d03d907ae39781eb08ce1fbc24d41eb8e5e203406f41d983a213b42758087011a023c0ec894103d609c441287ed0e5e03243c185ff10320c0c24d8aa308dd03263978483101217fc2fc85fb0bfa4aa492080c90c6a18dc8f788029547025c06185fb10124b223f6c7ed0bf62a8a3f6c7ed0bfe2a8e404886990423fa23f6c483156e03242fc92410fda03ec07c908721e60aac410928515f91fb64348faf10424a143f68f8490d304147e7480384aa461407c830684ab03ec40141eb904a120c55185c90b9e17442ff85fb25521e0c064863d0c6a19dc33d82cd0f9e09fc7fe81eb0742095417f88689ffb117423082549547202418192c910423fa423788190935250627581d903a2021c046808f104a2a8c2ff88091f9924fe7fe894103fa24fa7fec1f7041a260a7f4cfbd03ee08345d54fcd9f7a3f260fb8fc1841a2e927decaaf03fa29e27ddc45b07452ab608681869547120c55b87830b92173c2e892a90c7a2a8c410833e954711840f681eb05e621a606991d5081d126e33985350e1107660e884e109da13ac2418087011a023c434827704da09840ec8aa3019202fc0a982b90936148c29a8021038e025c04c833308ae0cf40f381ed0bae1884311840f1fd2037c1ce834d0db21aa43294aa383b2120c0e08acf15460ccc2308a6924e23ef40e08483012e0bcc0618027081e14cc08791829547076426492cb0382120c7dd8fc10a6602cc8c18aa3067e115c0f381ed021a175c8eb80269547070419e8a69004e04340f3845d1f92446c556819b15460e1c8604aada0a241e482c906d0cba2ab403284b588fa12d2551caa504262a8a7e4c0f11f923f9493d819b04262aba7e4c0f1200d3f067e0833d254d3f0606180210382120c19f84571f7b07b493885c9255d3eee0e0872f067e115c0f685c90bae4aba7d1c1ff14e52b3e5678f9b841e07fc53c4acf959e2b1a56bc5550a9e3522567c1f7178d29768b0915d0e62457a43cc2ef0faa468a0ecc4c910f20ae40e081d890f313240e181d902a60cf443c8a5c94f7491c1de4a5da2ba451c84a8aad22ba197456b487994ba03ec0a9881b1005218653d887890073f5c39e87371fb23f6c33991ec83b3120c0e981d90c0a18249208803095a195443080fb1fae2b3c7e08fbb1f461cf423e868500ca12d625a86ba959f03ec5678fa91f9a3e5e34380650d6e3e56476891d11624ada567c73d1f3a3e9c7e582150d0e019423e86bb11da247443588b1048a12dc1c283870b3649247cb4861a2ba2ab435b88ed123a21ac45888611f363f247de8fa5042a11f40328245096e0e141c3859b24923e52430c86122bd2ab63428687216d2186477891f10c22ab2114c21500660aac1144aada2c6446c860909506ba085c155822690d3138427684eb0906021c046808f09923ff480981c3159e2ab40ec86050c12490425686550cf621a47dcc0f91f9d2b3e1668acf155b2ab40a94acf8386076430480fb020a070c24181d303b2200c2e486050c163ee4256863d0cf64ad456783d902660dec3e78027068a034c96652b58386115c8c781eb23fb04340a7501389062acc15c81c123fa07643029241095a195433d901301f604147da8fb30e7a4002809d01310d33ebc87990f121ca421c34286b7042a0aac0198868a0272acc07c8fd11fa61cfc800c82312353ff60e884ed09d6021c046808f256a0fec95383df08a6115422c845705724b1c411891b259e030c29a80df08cd11be23780f1020a3fec39e8ffc88df40047fb90150e7e404a233c46708de0c1c07787352029) (ReplayFast.packedGroup 6 0xe9a448c89107714e060379380a73b138c1c1539b899622da9bad37509254e6601982a5250d4e5e01c835b04554e56030838726254e3601d84cd271a08aa9c9c5c90b614e4631a9228a71f05b408c46b1a46e1ac29c6d23711de200a9c5c5d30c590ef61ad918511220ef29c4c04105a54e1e2148477270b0ff416a52f780da4bda16cc38705b14e0e09c84310a8318248c1453b8a7617342a0535d8e524e04968801f26b94e0634980650e524b94121534f860a1a8490d5053a69e414a998c02702f6035a98ed33126393e563428f94a6ff0f1c23b537d868a0de29bdc2990ca51ac647786b0a6f3163c25653778c7e1bfa36bc6d701320a729bad1f30d614dce2c8814ea6e318249a9536f8a1249f29b6c45f081d4dae8de87bc872f0e5c0c552e980c24ba29b4c69f24154d9e2fc8592a6cb11949b1c62323394d8632d86b6a6bf17ec29b535d870a062a9adc6590d6d4c7601a931ca6b31d0c31746638cc612529abc04326ab19b425453538856460a9a8c45703cd4d3e2ce909ea56b0e1c95a534d869604629a5c60903a94d2630085930bb614e29a3c5d50c594d1632d805d12611aee1e783a88d7312a425386770b2918be35d862f0d714d0e30e81e8a683163c472533f80da48aa99ec06d23a907be31181eea67713fc05051d9a3b24252998d1f326614ce6998865b007223bc4558494a61f017498753378d0e090a998c65b0d694ad695c92b525a14c76285927c916f017c45b53178cb21aea97ec67309514a8e22d83a4a4d71174933c61d2339495684a80f11fd5487e2ff81d4916f4ae434982e1116e47be4358242a3b3424c2659090a3ab1a6426251c9a38a4c5a0b2c68702c942de34390b6a0f3016483c51bf89aa47520ecc1c103b146c63e99266a35f07048d850038d0e4a8a2d4c6570b5124c6343931c922b016448a4869884621a2492c04f2005247e10d921e922f108c8df490d89064cc2481c389123d23ae23e91ee91d3019497e48e3842a4952470c7d324d5236630491d88fd31f4c3f44227842a089a115c2150455073e0dd81ce892f11ec24b48d7875e46ba0f1c1bd03c512de23e84b68487085c1214241842e090246ac46123911fde3ea87f68ffb1f543fe47f98faa1fe2210c7d308411f963e987e48fcf1f4c3f347fb8faa1fea44bc8e3112d234e47188e09187238c46144fb91b213ea005c8d9001522d646c88b491832434460484b921a212a426c925109920c64928830917b249445e45c79262171a085c9310215222e498888a9173240c48b463391d618ca44cc8e90c65171e46985c6912f235c2e3484d91aa171a27dc8b909f50fbe44c83ee9063225c1f7410b909a042a005c83100154bc60e092f0a66b1a7c25f52e380be4b8a999c5ff10114b4603292d0875712141d54383890a0e0a7fec21b1ff9126e10c849a8453198411452b980ca4ae27c9c0371f25498e2439262905f120c41751e188aa4782920c483248149662419258a30f07048c34119838a04623bcc7db0ef10a7610e829c8a07121c28141d38382074a0eac1c103a9076e0e081da8477086411d44a78906129a256c48309591b663ee86d8898b12142624351843e0d422bac4890ae907a60e181e883df070c0f741e78386079a3f8c7d70fe112a624184a8894b120c25253058d464c12901c079240548e62419238a39f181c8e753318a5612a2997c40307fa0e92996c183048e0372995c56b0b594ca60b48026a6371cbc39146318d6618c438b42d98cb60916343821726360912169c2d307ea0b62993c06d24154c9639886b0a49b1a8c91444c1890a166c26051bb80da22ce34f922891631b3c37f489d91664ada1b6c68506da493440145338ce614ca43ac45b237521ae44e887486db085c23e886b1162091425b83850b36062a17cc2f906d94a8e10b82e30e724a8a991d2a10d694c8630f925aa63f11a41de4a7b94f61aca98ed2bf26374a8435b47098c121c2298cc8dd118f24944635317a4f2179408a8574a40f01e4903458b82221792233c58b08cd4c5610b82e90485125623d8494a627085c12252e9842e1a1c974531185b64b2a532c07504360e8453245b5842e16d2987c687259d4c3604d85e4a617196c34087390d694b1636792c4a6131b442f245a98e7e1ad22d1c5a90b454c1e43a8633113a23aa982c48500ee16ac262505980c2416297ac6010b29130e242806d0985247e02c869125e923e648f88f8922b0e2493992be920324544805303803e0382482c71710ea22744824895926222541f753018d86194a967c217259d4bfe3238726a5fb0e1c96852fb807e024297cc6c901214bde242869909ce130a97ad2bf0ed624763d4891d10e916663dd83a88b2f165c2e58598a5e71eec2d944ab890612aa978c60503a94bbe31b8726a5db176c2ea85aca5d70fd418452e9870e0912299c483009214ca1b6c2f3081d0d9e1b68367081d210602d884101014afe10b92be82cf1b2c37441098212059a973c6430c8a009a972c2db01b5493e92780d8a56b4ad445a45338a6a12a2291c5330a4617922d1c5a30bc94b8e34592b6a5c305e40db52df8f56194a48ec89d1231239e48f88e70c65244e48e8912a5bb085c02c92bf8d224afa96dc47b00621252420c841113a22dc95c52d98d9e1c9a924c1a924914b5e3a586950e4d4b5614c840ea5a7))) (q (q (ReplayFast.packedGroup 6 0xffc2e881c703863aac6eb8eb11ca626bc155853f0906009c10d830b1ce2520c17480e11c091ac61fb840905aa178c0e285d1038e1ac47558dd712ca394c15589af137e14fa4d7ce53055607140e389ad0a1a143c74e8e950906009c10d863d095213ac274828092cb375c75583f708120b542f181c5038217440e38219248a009c29f8e950a1e26bc0538964916b374c6e48dcf05c20a9ca4146b1916a0fdc20482d50d62178c0e285d1038e26c415382a91b9e086492280270a7e3b5c6df8a209daf47c4324864308120ffc18487530e4d26c61fb840905aa26c24d6c1c5038e26b44d780269b7f36fc28685091bb936fe6f1850f1d9526c60e281c7136226ce4d98026937f120c4d88026916b0fdc20482d5038a071c6f788b5004e086473282a5136122d61fb840905aa1ac47428def038e070c24184851dae3bb401a869300ca22d473282a50cce4a1c4df885e916b22d478b82751b7d26fe39492cf137d22d674284851dda019434984831dae133496688b5256d4b360328693038e070c439930f137f090c9668e188d63178c0e285d1038e086c01384830a7e1ac46f789bf1cca376e12d8dbf81ee36fa4dfc1c1054a376a358c5d10bc6120c29f848504ba0a9c33089af291a37746ef803b137e37ac39f8685099a1ac447149bf8ba2178c241853f054e26bca468ddd0a12378c1fb89bea91b0a9c24183f70ba200cc287850d1d96523476989bf8ea226e437089bf0f921fc2a46c2a7090a120c76486610e7e1a14471948ba46e522647786b284bb121424181c104ba0aa46edc9af1b9702a44aa425d838a07046ee8ddf1b9e197c12c825b04ba376c6cc8deb0062136c02d873f0d0a1ad447788f5115620fc24a80810aee06440d1814b1b9551f66f78df328fa521e6f98def0cae0fdc20482d51bae07141ff81c71ba60c2c1719483054e373c10c9245004e37742428ddf290b01942669002a90707140e389a51342009aa3ec6810cae1cbc0e281c70436009c24184851bba377c26686b511da4a24a3e5481854e373aa3fc1c7038603ac06c8dc8a8fb12146ef84cd25c647c46e44ae184262b82a3dc24707960a12a3cc489090a16baa3bc6730ce21642a3ac6210f76060c2d846d58fba1b542f254738c0a027c04b85e507f20aeaa38d1f5008a513a0c0c17d0302009aa37c37728a151b622e8621030616f2a35c60f0c223472a34c4f909e61a64905546788ba05c40f354658c4205cc0f454638c4205cc2de54618166009aa2fc45d02fe079a15ac5db0baa16c2158c2b507ce0ac2570c20903fe2b8229dc5630a75093612683a8a7b317d49ec942ea89f182ca27545d82720dfaa2dc6710e02191c3cd54518cf208ea188c60b28a10c3618883fd0619512e09d92f0a88710c4a2148e18bd64fac4704bb1a8962ec46785459848e0ea2a2bc13b0b252ec60fe8bb0a8ab05dc0db54538bfe46caa28c139289f10e48c1486985120c64434544d8ae60462a25cbb1104a512a8f5c45523d5512e0ff8d2ca8930ccc23b47fd8c2e11443d287fca84b509449354478e22511622886170ff5510e09c81d2a8831b84a1fc54b23d14aae32092aaa87b17d43f3543b85124f02a1cc111286f1dcc2ba5435873201d490c543386364fc23fec1610ffa21740f14877912a21dc15745178a2e170c313543185120c6c159542f8dce17d43f4542d8bea2382a15c43903ad50a63e385b2a84f19e43e75425919215faa11c2511f751bae37986eb0ca5508622287f8a6ff114c9bf541f883e1e043f248cf919e16829f4d1e90e8a170c9f48908a83b1c448d8541b845a0d1c1bc5419845a0de2a0bc7110ff550562ea853ca82719cc2555411a39a1f929edc46d236e1f9a288d3db0a21503e0a08594a81b17fc8c39183008a02c40968026a817107c44487e4a81319dc25454078bfe460aa02c61b0c59500e2b78118a8030f7404181b6a7ff47043f053fd836e299414253fb82720df29fcc7eb05a14fde116837aa7eb15ac2d753f380e2009a9f8c71123d14fbe0418286a67b18e499e53ed8a9e46c29f5c92b11a6189a8f4d1e90ff54fa645e8516a6d71a749b543c988a60f2423b53e78c3a46aa444c88906c94f9620182d0a7c70ff41684147828e460a5adc6e716b54f86246913ea7bf1e943fc48cf919e24e29eec6a309854f6e461892aa7b324a44608516a7af013497e53d58392410299ec6470dfd463622983bf2319415e12383089ea317fc15d4f4980ee48aa7a2d0571e9201940318f449e93415c7a880611e91415e02b805900b6415a556c1a71559139e273933c91234e8c1ae8890a7a7172c2c391c8a33f01bc8cf53d18d26090a9e7c10f06a14d3e038934ea60701bc981818e87df1a1c02c933726260d0c22382ef11020fba9e6c0731165198e2bc8662a79700c48df53c991d20e1c93953c7907e23d49e2c6870d6d4f0e2cd84bea783225443b82b2a5ff190497f53af8cf64eba9dfc62123391dc63b88350a77b0114241858f004e12b40598150a777012425353b98cba4e629dbc67b009e12b29dac09b24c54ece0188080a76304442ba53af809e12aa9d6c2e9266d4eae26f890c896b1a0439b84b4a75319b4274890ca68301349a0490d809224322dac68d0b694e8e1ae93a2a74f01dc91953a58cce124a9cec69927394e8e332822aa74313f436c539f868a) (ReplayFast.packedGroup 6 0x22bc6d782671b96016c6f98dfb03463854040886710764a247344dfb801a02b40228dfa9be703ac70448679066068c8e388669b9703ac7074daf801a02b40e192c893ab13cc5d848af801a02b40248db48d37015445a869b001a02b400a8f0d0cd21b3c3a588af255922d64ea800d015a004c00a8f0d00aa19a445a800d1be603ac70049d5801a02b411e804700aa01f471748b58d9e1d2c34a8653115f22bc9628f20915f1bfc05d8700913b0154006923502063bea419c667272d015603e8f0d01c2015426485331e12135426d8daf1d92259400680471b951ac610c8047004d015602a80ff1d490156070807d1e1a07040e38833090a227402a8029006200bc0168ddb259a38b40638e050596425202ac89d1066038402a88af0d62275445784851bb622d40248e388d630384419889d00aa22bc24286b11bb6012474c46b181c220cc44e8055115e3c340e281c71d32491470290951e023a7473e865d0d613a668f88e399d2a38560758e0c9c0b19cc9d548af9e1a4b34006868880ab227441980e11e1a015400680731d0a3a6202ac055113a20cc45789d59c0a27548f88e2693ab3c3420483ff13a93816786840907fe3a744eace391d7122be02a865b113a038403e88af1d3a2594023828092cb3a1478648afa3e203ac70088af0d63016480140559066121407080791bb6011435880eb00aa2592358c07923e203a470240559c2a12146ed804700f2196c07588af13aa1a0439c88ef11ea4ce491b883f0d6202048f880549c2b01e445a8e149d333a74713c0eb1c25385670a80eb1d4137ee71380eb1bf527568f888af26163812457c5e30bb217442ef91f124791ac635881230455227644e80e10092150c03e81c309f22ec244ec89d01c23a6478681c1038e040c05f88af115a275274cc833090a376c070807d1e1a07040e380c705960a0244ec0e11e1a040c44e4e2d9cb638b433a82cb04760dbc142483381c203fc4198e9893ab141429785351d3a49f474a48af9e1a0a7c16588e31ca522760e081c7244d20ce02d8f0d0382071c9138f0d0382071c44e80c11d0a02fc28285351d3a0a7c1658e9524fa394c457883311c5227634281c1008e394c94580491d2a27543428505113a124a945c0c5053e238c94592b6a59b14bc29a8ecaa44f00a4018802f1d2a394c29a921d8596031a790c4050bbe1fac3bc4f178cb6124a734cdfd25c639a2776c4df14413b5e26f8eb09d731b3c34f874f0e4d3ac629492389d570b1429780c49d0b14bc3444e718382070c4b7c96f03e2264a6f5c5d902aa177c2db83ff08120c247028e991ce23ac475c82e90b3a31ba6eec1c9161d376e0e281c7043601e40134dd785fa03726e4c68d0e6e135c98e4da98cae1ad26ccce9d1e0216d473e49bf8bee10943f340fd83d6228a070c0ad01c2375c07a80e51b52019c70240e181fe03e40778d9900ce3722056cddb015a023c1fb81c107fe070c07084770f0503866ed80ad011e07040e183df0f0502b675080f91d42070c5d880ad137e37aa056c0ad1bb603f44d9840907fe3a14187830b01c23772742c0ad1bb603f44d9840907fe47c445983091bbb09a46ee4deb81de37226efc1c103861e0a6eecddd1bd613346ef4e579d9e3c242668ee6936719cc02184eb136503f68f880fc9bc71b3c96b40fd9bc63a8407e8e569ccb07140e384830086009a72bcde31d4203cc6e44df388120ffc6f94de39bc603e47504e39a3e20c22717c7cd04f9386636492329be70c2c4df4def805600c46ee4ddb9d4203fc6dc4dd3809651ba6e7cdb91b6b3b3c2678ee69b5f36bc26d84dd1d9536be6da84d71b5d038620483ff038e070c07092270705015602a8e149b9748741404aa3809a2a8a6dfc6cf2559367610c821b04fd288633989b293ab196c32e8e95009e394a4e4c6830d6d26ce29484a8936307140e392e6935b1eac3e4877892b318fc383425d845e0142056c0ad04ba375c4ac89ad1d2926be39886b2935b010c4d6495984ba375c75580ad12b20aac7298041135925662e885e3091614fc12e8dd71d56143c05683f708120b544ac89ad81ea36a24acc1c115ea00fc0e48e2684bb09746f780e723e2386212ec0ad07ee102416a825d12b125968f88dfa84bb1744021803f0bc614fc6f382a912ca143c12e8e2e92cb010c767495992b2379c8f880e71b3909760e0825c92b303dca3f49559dce134c77d48b5838e070c18280e0910748dc44146b1838a070c0c881a3032a395c71c83990309042602b8195021109760e48af4815b0fdc20482d50bc607141ff85d1038e1ac445a8219044249144b280270a7e12144d880ad055209746f98ddd1bbe374ca43830b0e6a0b8c6f589d504ea1b1c6cc84cf138d02b62e885e30a7e10240e083ff1bde3c846ed830b1d0a0b8c4e480ad12b122d635883f708120b540e283ff038e26bc45a8dcf135a26cc185821b004e120c4aa8dbf144237cc39a89b928fa1d8c6f54a218382372a4aacdcf038225540548dee9367373ca4181c7038603840e281c71442086c4d94dcf9b9e52046f748b5935e1ac41fb840905aa178c0e283ff0ba2071c29f8483004e086c18589bf1442520c6e788b51bdd373e15282a91cc9288651082e505c23a22510c5e30bb217442ef8e0105c648f24dfc1c7038603824d7c6b107ee102416a85e3038a)) (q (ReplayFast.packedGroup 6 0x8e621782390f2a0deaa06c48d11861452994c16f26514fee3718289055d4fde11c879506fd4fce0b49402a7cb15ac7c251b9838a0d1c8dc533981aa4ce211bc237027a0dfa9efd3d128854f4e963800d25814f468ce809724794ef631191aaa75b103c8ce93a5813a48f2099c1330286009a744c6c71d11400e3009002a73711042218b7ca72f06042de538d89fe48f29b1c28314ca06da48fc91f00e24d8a9bdc31d06523202977c63525dd4de620183f508124b5a9abc40307ea0dea99cc0d3004d4cde2de853103154cb61a48778a64f091c1d24a4d8d921f3a525ca4b149a194a992c6e3184d4c8e2fa85f716614c86116837ea63b1ecc990530b865a0b42973c347004d4b8e21791b923ae0d243294ec98c0212647648590828f1824218814711b2460c46a870925bf04cc013429d89fa13fc14e52bba3064aec15d52d7a3ae4dec20752cf888610fc5cc52cd863a0c8c5f7528b88824a2a962c07309e94aee02280c2a56f0aec8c1804525814a2e21f8c4ea4ff0d24207527d80ea247a922c0cf178d48f62de919d244f01bc06d521d809212b28f8c01f0315471e3b98652a38314bc2b0505789f24c9c2785003893214da7fec62308ca2012790c7210ca537be3028dee9d331b9c74c4f01852a4e82778c435017a0b52771c45d081d3b6e14a86d89da710c40a34ecb8dc2153c8e08eb89d93176c29b4eb98dc250f2752c1410b2d3a8624c85969d3b194c3d7825307491ee620182d68f5f1ebc3dc86529d3302ac1594e8986723a2274ac43123053a260478e85845a0a1a73ec7190e36194a73bc44f286539a62ed93d29cc719dc9de44b589a212d26d4c6871b51396e0e094729ca7199c9c6416580c20592384c00f0e11390e22794169b6b0cc46da4e398c1e470a454c07911511a6e340869a939319644e445d18cca1742717c56b28ad38b621893fa9c4f01649d6439782260e5a0dfc05d259d042e0df810a89f711fc27d4deb8c2e37aa6edc44b1bb5385601d93a49c2701949e84e0f8be6507a331c0390cc538360d49434955b01a455648eb884650ba0a3c605028d018e03188ea9c13115c9334e058e6a1a2c17286cb0e2d23660e088d891ab070c46a48af8856075a1b5c675115d043e1b5810e8d6319dc3584e0189da4d5a24dc04f093537f622b94629bf748e429982ce9be70aeca3880c29bdf460c15d8097242537ae22887f89bcf091c7dd4ddb8c264f7a6e5c435281936d6125871b23c936be6f48de70bc9366622d905694431114388831f23d127562e485d30f2e503a4d8c17108ba0e8a4d6d19d17612596185830f012e4fca45ac42f116922de21783d9045a22d69f293f68f631ec496f41ef88ca07ba457c047059608ea456d32d269d22a6353920b0c42219e7fe85bc821f043c3b8483b80b24cda358c04d26f11a6e32b93248d1301a408681a70315178e0e281c70d61176634f87228ba30d8411544b580ca12d2279c00d2451124e24c84f887ff14a438240e1a646090a063c3870489015602a8db901c202b40e192c901c202b445b8f0d116a031c26486890a6a20ec0e381c1017e0a7c2828e850d36101427940e1810e031e07088b71e1a07040e38e85017e22d4299829f018e26c4029806d00d6019c034925507fe395c34a86970bc637ac72143ff838e070405f829f0d12141478688b51076101445740c79e1a22dc29988b51d0a0ffc0638091092612146ed83e304fd124e3448f0d038e070405f829f0a0a22d472b883b115a398c76984058cce124a063c8b70d123c340e381c1017e1bc414f88b5018e3a14029806d00d6019c72b88a90bc620ea1ffc8b71e1a071c0e080bf053e14cc742826909860ffc029886700ce178c75043ff9e1a22dc45a85330382130c13d8269038a0fdc2ec83ff0ba210142ef81c301221f243e2859106f616b41d2815112ab063c0d948b7801a00f405648b58382071c16580be915f3b2473b88b71c1922b60e081c70182141405f829f115a196c24991f109e522b68f8869a892700ec249483b9ca63a5401d883a8bc7178c78681c1038e02fc16588ac8bc7178c2ec85d10bbe3a2476d8f011de24e6c91e48ad89e61a6c274885f0e5216d46cc80f31c011a6e76580f31c1913ce84a80f31bf913a601d8667250d031e0e081c7017e1bdc06040559e1a015434d80c709e636d4274895489e7038434d8ea11e1a040c0758e851c2601cc8f840c78d36031c4b280e0818f031c75084f302063b8a454c40907fe49fa279c4f323e222d475044f39d4201cc45a40c781c23c3402a869b09e622a40178ea1115e3c3402a869b09e622a4257807d0382071c0e182cb018e14d44ea48a9805e00c40e081c709d237bc72d852f243913ce34d8f0d01c23a144548ea10d3622b445a821b095e01f40e281c700e2009c24184f3143122b620483ff03860c2c06e88b4915303847508f0d00aa19a4367874b115a1bfc380852f059622bc786852f0d2a1d2c367872705b622a418288b58206389a454cf0d0a5e141402d81031cfa4b349e888a9274922be0819094915b3c34070869b0382071c06086fd017d227600e92ba90cf006c00e86690d9e1d2c34a86530e4610142ef89ac90773c340e081c7018202fc282829f0596394c3338493892622b494344e989d2288234dcea1001a02b402380490052015444e88b50d36) (q (ReplayFast.packedGroup 6 0x2562ad9c21304122c6a5a4c5ed0bde17a45a455b187f60462ad7c21b04f956b68a3915d09aa3daaad5c67309494876339921c882f105c20a841915fd56a605580a715c54db63ec834526d92c461048b10ab4f069c2de54b580de01c4a5a50cb85ca0b8486555a585d243f2ad1c323063a2d72ad0d0d5215a0b8c8924d578bda17ac2f48d56ab3f189455951f1802e47c29ecc6e708464f62a8ac61502c2078a3c4c7892a292186a1888611c85567690781b8ab37390caccd1e31d71565e8f187e6ab2b05d412883a8ab2719a48f6558d883e4fb2717c6051c5d535ea6b958d0ca5533624d823b0cea14da06bc0d7299952061ec9480a81b08bca065589816e04dc0e94f55873a5622797d2811e5e03e47aa54db801e536aac8c1ab0b79563e007800d01b1035e00f801901ad471e8e291c70bc9563644e802301ad562e27a8562a0730d741ad9038ab13044c3ba4b5796ae081c6904b559a3e081c5aa47758eea0d42ac3c3e3036d55b6a27812d2ada519aac2c6710f35560e1038b3aab03342cabfc1fd178d55c630481372ae1547e0b5951e96472c8c10381fd15d52c8e59181f1175122964528ddaa36f10641d78e0f236e4a42abecb7d03e22c12abdc1772af3019c0db53978c424e5aabbc03d035d32968c48ca4aaeb383c6b242f18c4249c2150c41b05420d741aa82f0aae726c417a946686cb104c1b240a585160294159557181720752ab7c34b1bcd55b6a389338aad705c40d95307842e4c1c1205569858a0cfa444c4190fcd1fa644487e8aacf1eb43db86eaaacb515ca5352998d464a629c6c569091a15ea778c5d527191bde37b8ef0aac71e045e747e9883e1fa2ab0cdd30505379e1e68de6aabf003c00f814e86b347fc4188359055d4fee371842312464fecaaec5bf0fcd4fee14484230fa647fc418835527f5540649788b0a64b4c946b08c3f0dca3632992d5010dc24c92a80d501187908c611882ceaab7091c1e589b0aab308c4169554f8c0214fcaa7853caaaf0b3c36786750dfd535e010801b01ad0d061f6834129ae0baaaaac01f0032036aaa9c7b324e155463da8804aa9f12642b1554d808a0522aa5c7770ae60d42aa4c3af19c1551e1a683a486c70d0c1b15545865a091c22d91e4aa87139404855418b2616543c984a8aa7f1184322864b0e4653d297cd2f904f954f63d293e0869f0d3c207553b803e0044060540b8f0217cc091940a89271b24249452188aa10a41968520aa731c443fe5537883e3ae2a9ac22f01120a1aa98d5311af154ce11780bb05a554c663887111ae954be01e80c0aa5b1b849f451df88ae477aa95c33708ae10a4290552982b60e52a93c34b074d54961e683a4aa471a6432955218d920a12a8fc34b1bcd464617e833e8fc7091c199845723210e5622587a5072a376a178c89b125a1f8a176c2f107d60bb2a8ec7930f123c82a8dc03f029154660b48350aa2f019c06d55158f26194aa89c54f2839544627285ae9e431c7c790549da8ae5274061550f882a0acaa86d0111f9e038c7b5550b86fa012c1bd5509861e0c2c03892c8a8af005c00680c28f3308cca2b460388661e6430187f0aa0f154c6965505866a20a2a81d219230551262138455289154063738d5ea9ff0a5c059933aa9fb0a8c3f154fb8cde19ac1bf54f98ad6483624c920ca84705fca1154f78ce21c02a7ac21d04360c2aa79c423064e1b8c48b94f186061f8aa77c067259153b633a8700a9d7092c18654e9868a1e543c58e9ca5ab1f7496a42ff85fe3eeaa73c56b0c0212642c854e58c7e1c02a71c17f02f6009aa70caad04f949fe3ed927ea9bf0114023837ea487180492154dd88ca4f42a6dc00d01b551fe2b985e4828710c40a1947ea9b302ac37285f127d1535e11e83a2a5bf3b4c21881c10c124e0c46c870925be3a52a6ac6e30e223c8aa69d42d06060ac2a67c5491a593b8e1a28ee2a59b4b34a678c5a856302ac37382b0a9a309fc143806b24350a7614e840e91d70a2447554cf863a0c6460a54c7a98e1f9aa3ec13d28f953360378184855b0a2415654cb8a123852177c44f0e220bbaa64c4572339531e2dc87fa91d7108c47583031d315316223844f19dd530e22b91dca98317742e78592a6170a4498553e98a9e0c84227871127d152fe0ba9422a97b190c3248722a9771a8439254b98baa02c4050532d8ae21eb43c5932ca96f1f1c7fe54b5868a0e8aa59c5bd00de4672a58c42f028602dc0e954af924252b68c98ddaa9574b2c0f354a980d20612a53c03d0121529603392caa5574aaca4354a386d2103aa50c6c90505527e034818aa93b00440c553ad8c464eb28c7c337231d526e7d88f5701c63fe287dd0fd21f21cc487d549989921adaa4bc28704fe01ac53a5495807e0dfa971c46325c5524e3098e42a81b02dc167491f8c46119448f487d90fa1524a06549187f64f42a47c173036552363cb814106fd521e34e87bc8f7310bc3dc8378a5c71c8438f92e2a9071b6c15954818f2a08d41bf547f84660de2a3ec23306fd51ce2318623238a194c99c8721062551be1fe82d6a8af04f41bc543d88ca188c9ef543580ce01bc0d854338f1638b2a17c177097616ca095c48d0a2904a609580030251507e2e585db0a7d50660a0834727e54b9e10f92e6a82b1724a0a54178dee243aa07c13928310a563ee8295081d) (ReplayFast.packedGroup 6 0x9b412d82750fba1f6c10c87cf0cf2194c33f869f1d463c4439c8e811d463b0478a8f111da20e24171865b11ee09022d5c25b04e20104264805f260a3bb413692570cfe1a7c7408ea31d823c5478883890e720b8c120886f0e522404476863080bf09b412d827100823bb402f85a9ac3a12e477484d11d023a8c7608f152c2a019495f86570e7e23da02fc4b924ae017c75144b99dd21334768405f8c6a1a74774840b08020c2c26483f9099a13447408ec11dfa3c4476882e313662434b0a847705aa37a423582a917d5010613a8f0b26c21ca4138826d0fba1f64751804109721a1c7228061272a41b412185b51d863b1c16d93068083096c13682711d4616a447788ab00be19fc34380412c39017e13693611d461ca43ed87d900be12e4987824326260b6c1c28e0b1c061a8c2d587bc9c074a2439485b526260e1412182db0fb61f6470187bd0d3a4ae47794e038fba1f642cd84b71c05382e1c282711d824d8439485b5251209c413683f90bae10042e792bf1c3e3ca4a1384771dee11ac959859b0d124c0c71b91831c16023c58d93d1039237e2705d2892566166c9ae44b984b63a02020c25b090a01043ee87db0b9e177410c92570ca639e433c82351d1a198c98b8e2280bf12e42638ebd00bd380e9838ef280bf096c1388e0b097200041368ea30b5223c444288ef11561f7420584010fb239ec02f8e031d7e0b6c185869d24ae39e478b850508d64c6c19580f9053e468c6ea4ebf9cf6017c70180dd0bae10049e880f91ba912e612d84b91d023af60328ee89c173af40328e748973096c138826d1d46010425c8e0b284e1004205830b2c2e3afc0828e7ea84f09c424282750fba1f6c10c869f284e194a75fc4012c2e58640828ebeac330e240828f06ac2f01a427280dd0122518c7a44e0b8972096c136827126c23a8c3949617261e387c1c48e0aac2f175c2008e0301e639fc27289ac8973101c200825b04e20e9413693611d461ca43ee840b0fb212e418496192c3e4c3c17196171c39587e3ee87d91c060b94b0b8e8aac3309046258e0309ca03cc73f44b984b64d8439484b904823a0225cc25b04da3a8c3ee87d905b612e474782e31e52585e34f872c8973096c740825b04da09c49b08ea305c60b6c2038401074a01a44899617011e12143ee87db0fb2086406d91f10b3612e43d486530e5a1dac33c8f26ac2f096c138840708020e94669536184da4d8475153738e6e3a6c34f8eb2a6c3096c13888ed0b523bb298bc1a7021a4dca983c69d0e59495e3ee87db0432120c33d86529ddb09d47854edd85c61b2c98345a980821f743ed82192c2e121476e867b0ca619fc34f85a90c5e495c3a18f231dda3c0a76ec4850fba1f6c10c93170ca619fc34f936124ae3b7298bc6750cf258643438e871d1a1cfc98b56198b524d6c7925617ac2e586477495fd1da1587634286871cf5586e317872f01bd58663ee87db0432120c33d86530cfe1a74b0c85a91d0e18bc4d987431cfd586677480651d8216a4b0a8f150e8642dab0bd61724ae3bcab0bc68524ae16a479195fd1dba26cc9ac8f02ac2b3c3c4d98efcac273a04751930f1c2d58467758ed5099e36f276fc65b0cb23b7ab07d3af0aae4edab06c693037e582e39584e8ac13010413f488391060caab03c65711ed58161539286ac073f2c2668fc4ac0323dc98755ff8cee57a2afec65b099a200aafdc42b03a5038634380e0a5c71f6497155f98b7a2ec2afbc61d08ae16f2968c4c90abd49ce93992d0abeb019c04852b38d264acaaf9c35d054e089aaf8d099224645e401d93a29aab0d7489e4c3398661b9c6aa55ef84122bb2af6c61927e957ae3008590a72f115c9cb41db8bfe076aaf4c5f9233551de007800d01165672984d4770dfe1f749845529868654a2af3c33708524dfaaebc4610c464d942de81692671547e3c895d6aa2b0ebc23653a18d3212fa376c6ed2741229e3ea8289114e390aa12ce0f0f0250923f1c3c50fc5533e2a694ce8e130704384444988925452a3ec3cb2a3d4fce1eb947ca64704c49f945d18bda4c8a204c0370ba10fde20480550db60fdc16a436d80ca0db29aec06f26b92596a7a8964a66301bc99846318d0218c2225c44b189157963dd85acab4b10042f24c53888a110421f8c52a1973d9426b8f749fe3432c7f8902105c63fe2865d0cb2b4a4292af1c4230fc94bce0bc92f2a91b2e446ed8baea71f0f6ca46501b825e4e3a79ec10101e23cf27b9cf7301d2406aaf0c017001a02faaefc6a70ca5576602484a8a937526caec8f3701ee3e2a90ec53524390a6e14d86d8abbb228423655dbab8a571e7b295c71ee9576607380eb1e61575e21987f0abab0fec1f8837a8297007c00880c2822304440a555c984325722ae9c60b0fe1537ea6f890ea57b109c95e55d1813a103aae7c2550a79573626d912e9dc7070c77155cb8266460aae2d5c5226e133c8a655c9843a0b42ae3c4cd1ed1571626a84db2251570e2f585e919f54e3e2b9938eab830a9c1528fd2ab7f48e4252882f0cee0dfaadecde901ee36ea6f9c60b23ea025c6f952818d1a49d2335c66b0cde0dea797c66d09553cb6797928101f6041479655bb88624b9c1be837b043204caadcc3d702824602433c6a514ca219aad7c2192b5d56de0548adeab6b18f43258706a71f0d1c9c749598c6a))))) (q (q (q (ReplayFast.packedGroup 6 0x19ec3ee87d706e208b47928df70a6a1c1a16cc0570d0e016498980c724ae1a7416c883b05b6163c836838511da4a24959859b00ae00b41358e452c2609ac02085d708024c0c9e88f2c8b1f040c78342d9a4ae1a7c0818ee4818f01642da8057261e495c41d82db01ee3c4434f869d018e384477b8de120da025c9138e40818f495c02b80590b6a031c4768f110d3a01049878f152b7a385c836809727023912063c0590b6a495c02b802d04e6031c34e8f10818f0b0402c85b524ae0b6434f80c685b3495c3548ed71e450b0639f8da8818f495c41d82db0fb2586c354408186de126a02fc7dd081610043ec869f279a0c243964057805a09cc020826b1b7a03fc753402d80ae00b478540578d7e0864337804f04de015c3ee87db24ae194c77485d708021f6420385dd1da2133c3e283a500be1b2450e89f10f4a16b450d405f9d1e3aec20584010d8a1b24063830b1e520b8c4e34057805a3b0402082191b7a09bc33786bf24ae36c402787dd0fb6194c02b805b8f8a371a02bcdab1b4e1f7420087d9080e1e741c483a500ae27c402f86c705b1015e24585a8809f1f743ed84852a4500b65f5802d1da2136c32d804f107e23d49e28e80809f3b047408059034a12da016cec100821aac14282c117d6013c02b802d021a3a0402d8081098319647894081805613548df819106da038c0378e16809f00b42c7804e80b70104355828500b6495c3eb86570cb237dc79282bf0a6a256202dc2c117d63a0426a8f96805b3a0434b862f005a38c2027c4d500b612bc92b867f0cf6013c35580410fb61f5c25693af0f3613dc2ac8353045a0ddc29584c11d02020434bc1a31c6102060409079107a0b6c449931f067d18be26a8840898300ac0168dcc858301046dd82c100821aac1428f0f0ebe1a5a160cec100821aac14282c11dd2495c2eb867b0432120c2e787dd0bc2103494c86570cfe3c5426080f51baa4eac2ecc1011cfd130647b92dc85831cbc34b848b18961cc478740c78fb252f202fc40b08021c2c171830b0d92271a02bcec100be09bc02080c717d6015c7418e4700b21a4496e819d10e620fc2ec8ed5006202042649611122a0d4c26082c128a208ec78e86352786240a260c00d009638cc26090588bb309bc741819d0582126c1a98914858309bc15f80f51bd9015e02f80c705823a0402b86970d062fac02c92dd10e61ca441f88ed135e39240ce891506a6176425b8ed88bb31a5c24d82bf01ea37c202bc68317d61cbc19c80570c5e1acc26e84db09aa195c2ec88f30ece3b32479c49b06a624540ce8e448bb339fc73c8e7b1dae3a1a02bc8ed11e623d43948893107e4b7471d8057071606741dc84b706a6126c73c42c1818e017c5f582c10bb21d5474545d98bb2016485b84db19ad0b062ec86971262195c72482c11d0d24c634186b311da1ca449892dd1c163a2a498ce8100b224c22ecc6830e5e1a5c7018e871c763a2c32b8e0b0d6e23b494480630bb1382e26a85d98bb239ea701c72f0d2e1a0c02c92bf0e5223b41608e4b1c924aa426a85d91c811a5e3ee87d70d2d0b0602c92bf0e5223b4439883f0d06067448a83531c0624c404080f525521954014823b05820afc6f84e03833a016495f8873107e12dc66bc4d5189517663ee87d90bb1312e7748ed11e221a7c92b4beb808236ea34bc2c129d90b663918dc2818f017c137804105b236ec74080c70d463c5225bc4db2765031e24287dd0fb6086492b86530caa12dc7858059018e391225bcf0b09b63b4216cc05f04de101c20083a300821a5c92b85a91e8a12dc5f58dbd1b4e0b646d84beb896e312c5f544b78fb61f647238e4f1c8238fcb0e87bd0b3612dc93d95fc98970e1c0ce8c4b11d24ba47754c4b8fb61f64438887310a220fc92380810b3600c43de8ee097d73a0c71d8e7b1cf2067432d93ca8d2f3a0433f80411e8a017c13786970d3a3c7c6e38e4f1dee1354974819d10e61ca441f88ed01ea02049ad8df9005a3cac15f8dd31c6d1a5e33f80411e8a017c137840708020e8c3548697070e368c7238e4109aa3e545f546978cfe4c4c39488ed10e2224c31a826f00821f743eb8ee917d61a5c16d832d066a1c046258e031b7a370c6e089af8cae26ba625c67f0082312c6de92a91b81312e31a867f033a41e462583b88d2f19fc989872911da21cc41f8871112618d4137804117d61a5c39783390b6e335a701c041033a13541dc961106a6126a66bc0410c5e36f40ce83b90102312e1a9802904752fae6d18e4709aa4d6c3df8e4c8d2f1a5c26492b48d2f175c200869717d6370c78d84d52bf12fae3ec8beb0b6e33625f5c7110b6e335a34bcc4b0b6f3c2c26a8dba80bf010414286bf0432101c20083a300820a14337805f0fba1f6c92b8653090a16a436485d70bba12142db840708020e8c3ec89f1143628743d28ec71d1e0e1c72745a99b763ba42678ed080bf1f743ed85d70fb21a5c3de94790ca5010612d826d04e201042648eed00be16a49ee8bea9bd33b4426b8efc97d7101c20083a30fb6175c3ec85dd2c3a16bc25c87bd0d3a3b0477484d11d023a8c788961517d61ce4b034beb80ca23a471e85b51c9516a6776804104e209b412d85a900be010426485d70bba16c499f4b23857616aa318c6590d6516ae5708b2280bf16ac02084c900be4c142428eed04e2) (ReplayFast.packedGroup 6 0x22dc4f5401d820600543748483003a0cac39783bb226e40748b7865f0ea61d9c8b890f90d161b2c1728e05047a059c47f90c7091e48dc12d9605212d0eee195801d020600543748483099a402c89c83bb091242cc13090e10a5a120c00a84cd06561a1408191390cae1cbc47886b28a5b2404702875322751226241848901de4382244c4830eae0ce419a913b05d226921ddc015099a120c374832b003a402c08191390776424415390e104c21d5c19a90b30cf244ea1ddc6570d0a1cbc136825b21c25804859432b8776120c195401d890600741dd832b890a395c442402388c2518a00ec01d0dd2040c00a848300461cbc195850501b60cd42448685099a438489c86570c7644ec296825b21220a9c04088f9291114b632b868505b614b231dc68505b61cbc182852da166019447b82428913008c00e80db002a1224345869322e20c1486344898206008c00e832b01b60cd43978753090644dc8b7865f21f20b6c28286e9002a45c40b3d16f0d9608f438b90c711fe096c47c883f02cd0cae26483bb0906121472b86cf0ab908f634586b48207132436d823d020614bc3ae832a890f17248c141038c9a040c3b0875b0ca1040e24381030a5a122436d823d0dd2193431d85e509921a542b1463b8c9218ec3eb83f9081600b4785870104f20b3a34ac6e9003a008c30e80d90d2a1d4413c8fd701ca40723a8cfb101ca3fe234ac023003a187406c80f901de3e2a326c1030a5a0054264848509061334b01869501f243843b08483003a008c2b1861d01b2039480541038db608f4264810306561d843268651a1f203e47eb464d802a121424184cd2c0603e487043bb890a120c25c8f0a8657192431d86ff0fae0caa081c63b0eb6040c195423d8dd212142418e5704f2015200ac6e9090a08f485c8269229a120c89484d7228e0054481432b8d9e159200ac485090644a4374823d217209a48a684d7228e096c849866700760984873801500460cac9dc88e32c0a3f2c14f890c86570054264801d0dd2121411e90b904ca444c13090e704b6424c134914d090644a439780910322199c4329237112623bc23586b307761a041c29151269e194211ec4850dd2132400e8015047a444c1f18090847b1934242848322520cac374823d21ce09e48a684d70ece451a11ec3ad090a424c11e848322520c5413f846b0e5e199c01d8105228e1d443ad9151229e0b8c15388832c09193624286e9090644a4481914709ae1932486c0c30a5e453a395c72b23091946077900e8c9b453413d91130656424c264801d002a02440c8890c804b194432486430c76009400e80150c9a008c2b1855f01b6036439185fb060251ca486c485090644a401d87c90f8a454c8aa890587122242481c4c912050cae1958485090644a43748275229a135c8a38ee91dce22162648884920712147748ee7110b1b3c2b1432b8dd209d413682710992007400a809103221cbc242914d0d0e120c894865b21ce444c31d801508d60cac11d835314f50cae24290e7229a03bc8078687053e121488990e708d61cbc2419129229a196c00e80230d6623c444292e5065523d626690e091e743bc26590e09083121424191d8907f425c153916e8e0f1c1c89784cd22b91c1e26884cb226d1ba626486e90906121438386c52b8920f630f85e48e0f1c1c36284850906571a383c4c90dd31c1c37485628e5b14bc16280c28dd3121424185a90dd21b3c383c48509061c1c7b28f6909963daa383c48509061c1c26984d922511c1e2428483225e133c8a346e9890a120c6e746cf890e1224314862b0bc91a5624186948d8f1cac9d146b580ca0b8c48285b48d4b11842de4697890a120c364808f09e91a567688ecf238919ee44e80da8cf30ba44e6412983920684094466fa202167482f41f396662ef40f98d008cc71b3c369830e8c5f197435a458f8356527a24ac49501fe03bc79b44959ff203a47ab43a188461b8c2f687e686e300ec24a436f8c5a20a202fd27700bd0dae3ee86950fb21c8a16cc75705b10bde3d088e685b31f743ec82f729750b0669987111a5d040e3ee87d70eb61bfa07bcee91b76134c77e40c79dd23c2c268961481031b2c39886e880bf1f743ec869f00be1d5c391402d97d600b412b80ff1d45015e3ee87db090a577a020c7430e6e3aca018c7db0fb21a941d087bc805b00c4016826b1ce6010407f8da680632fac016805700621ca4476808109aa1f2c02b84c110050206018872911da015c343802d04d6020408187cb24ae031c32c80f71d6e13749ac40818102040e3e58ea31dbe1a1c9e286b309b61ce462540818a8602043e580f681031f2c34382c10102040c26f8e9a8583526475841038102132426f82c11ddd020633d840b07f2173c2ee93af121a165416a8080818f031c26e86b50e864dca063ce9f1dca1a7c78187390d6500c602c8057005a09ac01884db09aa031a07bc6570cb23c947828ed71de9031e75185b5189500c6016826b00ae031c07f868700b23a5c018865b01ee3adc35b865b11de23d4455883f25b6198c25b85771c520644025836f029e04340cc8e3c81ef196c3ed87d706e219e43cd8577092a47cc9e240c7805a09ac75180590b6a031c07b81031e0503de063805724ae00b434e80f70b1e0b6416089c90c5e19bc1b593591bc919be9ac8efe8c5f)) (q (ReplayFast.packedGroup 6 0x9dc6e284091b4204340d4836d1b66017c1c18dc30c8a24c41608db1009a4ce20c1c02f1076238c080c2db249503b612f8e8081c300b473040079432001c020c7cb0981001e00387c71e29001e50c89eb13e2001c2ec88ff01da038450c89eb000e17643438217246e010447340ed93e2285a070c9b913d60dbc4f88a19000e03842ec838d071e1a1c1d687d10fae1f643b587a10d6e350c47687cb07be1ca46cb8f2719ee20ec1738419252611b2020c9b913d61f341b789f11432001c07085d9071a0e3c02083ad005a1f443eb87d901da350c140847519ee1064236889f1142248c0808c1f065a0ce46338d41051e1c3c6ca889482030a3436f955d112903b6343802d0fa21adc476872910761c4c1478f031cd63654017822b11c603b420d83ee81c3001c50c89f1137227ac1b7802d01c239ac745865d00b20912070c007143227c4016810100b2060c07087c71cdd04064f58e7f0202001a0c1c681005a0164989872911da272407087cb1cd9038632e8244800f00540208a1913e226e44f5836f075a00b43e88dab1b6e369c6e18da51b2611d410b86870e6e197431784b511de23b46d988ab246e1ca447e8a1d1b3e01cc28780a3012e0384003800100c208ac4718da308360a7c9828dc7047e090417382f705b64b1c19f81830ebe13146e0864529964cc40248db085ef1f443ec8cd919861fd4389846d11ce227c3b68894847f106c0038217047e0e3c1a186cd05ee1c52366c6cd0d964f02070c02d1b4a1a1c31788ef246e143c039865d26220382287c02d1b4a1f742f085cf0fae366c019822911c6370414f875f0a1e1c02020ca1913e226e44f5836f143609dc0168e731d3e39547598e070082197450ec2e900ba038250dc4010bae57e403381ab04ee02447398e9f1d66010c01e8e971b92376250cc7cd1e1527c63e68f0b13723a8c13b89f086df3a8c2eb85cf0fae1f6423a875506dd28269e286b70d063a3a4f8cdbb09ba3bf24f5c9b904be3a8a4acd3b90d0e522a35cc5cf0bba1ae2154c5d708022562152c02d054a0aa473342a5854e0a946f849cd805a102c1fc82cf0a661b3a4e3c06d012126e60828efc803b15dc00e49318fae24c469849a5862a00b414049598122564496342a9855237424a4cd7318de1c446b742c18582318a498c03b115648dc1b887810455245633b8056922306ac048489d913a48a2486c5d7080257e2481c02d04fd240601f8069034e024247fc8ef278923e61f8918291ef15ac2c84675802a0b5416880972449178e20183f506f1143e38286730a7114368138f3f03263d1a285c0150cea36fa056c0150bc602b2284c50b0a1a3f3c2848fc48a1b1434287912e8a17457c7ec850b227122fe46488be91e70ca43a448f18642113c9f848c1866e477a45cc6111c8522de21491ea914f0ccc363488f87aa5122442c3d328b9220e22788a690831b8c73b41678bda4fac1d04015802a059c51a820f129120fe215937e90570aac15290f28f4f1b9473b47858076199c3abc4cd26e91b3e20586ce86570cac37f47518be615a409194248e47234c93447178cb600ec9ba47078852477a374d59728891b7637f930a8d9f00b41684025865e0092363c42b08ed068e0d190288d6b0f34a2c46979182237a34ac45d02e24e7a347c7971d491a2e1238679879a09fa1dfc427077d19be23294628cc33ae437089291182145232fc4652479194620c94108c9b107c8e68e0e877f0d141df837c8c930f649904015802a1a5c50c46438f3a18ee30894208a5b497c313448f8f8a3ff2244c4891e6a03a47c8448981ea039479d4485890a03d407f8fb4890b3d6407c8f32890703940748f3288f33ce407a8f8e86574624380416782ce1b2419543bb8c3216b2195c167104a121424184f5141208340478948847b19bc87341bf8c3216ba0b3c0151431040e22b93be804b1154762401d8a0a125a00ac01509061ba400e870704d2040c859806504f6009413a884102ce120c3e487c5227a44fc1ae92bf0712223c1db416789061ba400a801d0e0e09ec012827908d623ca081c483002a0074374870704f6009413a884104d2132c01d90c100ca1f143e49165047a458a012d10f0996446a00ec6e9003a09ec134827504f2005424187c90f8a009487090d52112429487f91010076019411e4025803a1d8c3e287c90dd209ec134827504f2040c00a848302ce1a4c032832b077621b491b80252122443c89e86612be50096374801d04f209a413d876309921f1400a810304ea1f240b38693037e01941dd886d246e120c19584790cbe12247308e5f1fd6423484e909f0ed60e240128edd2135122615384e88777192432185b504860b6c1dd92bf0e4e56821ddc6490c861c9c8be432ba27242648bd912322f200ec11ec6c7257d06fe00a81030dd2007413c827504d209ec3b187c90f8a059c3498483037e21b491b823d2be244e211ec01502061ba400e827904ea09a413d87630f921f140b38693037e21bc480886d246e120c702832b0cc20a9c113823d1aaa443a195c01502061ba400e827904ea09a413d87630c861f243e281670d2606fc43888b90c92423484e909f0712426c3b587a70fe61c8a11ec2a72c19059e23c8483216642b484190c9219a433c10a866700760a9cb02835d0ed61a3c42f8865105624443c286dd1372) (ReplayFast.packedGroup 6 0xb42f085d70b9e17747308ec10cba03b4774880311de48dc8c28e3126823c4c12093a3044e00bc0198dbb1b5e09842998ea3054e3c3a0c1c0c70082016c0038ed124ee00b4730803b0cba1f6c3eb8ee91ca6200c1a9824111de22ac91b83711c2a13a42bb879b0ce23c3c153936f0dca1b9c7518efd0ece34fa076d2770081031e020805b0582001c02d804101da1dec01686591cc2090493b86ab1dd21a142db84d1018e3bf40c1923711de1acc4d7873f1e220b6475141839dd2134435585b7005a3984113828f054903b676080ed1b763c4c0c182c1a4ee12e2152c2611d45060e00a802d1cc2197410d86ab0fba1f6c33b934100ae4ab43298e31018e3c4433f91850e62522a076c21b09aa136c7898ee9122a3b42020c05b0d56001c016828300b6001c016804105821d9c19c818301da0bdc1b682a50b9e178402082c10ece1d7c19a833901da001c02d818300ce0bdc1b6853d0bba175c916875506d61a1c19e83150e5e1f5c203865d0c5e23bc91b862d06de024435c85931f262ec4ad9822b136234ec6798c6519aa46dc69a436f8112054a1b6c3f90b9e00f48c1825486d700b473a8e511d0e3a2c34d88ef246e461471182f792022432076c00700b6010416080ed0307005419e8339066a1d9c3af83f90bae10042e78de9008618b417b919d0b560aec8c189012682060c04881d7025a12ac417863d28c10bde2e785d70c5a010c1fc840100ce0bdc48085bd25962c8a17bc5e107f2173c8c195cf0d71060e016806d00ce060c92a42c180b61aac00389028083016c3558007005a010413f4065a7ba16ba020c05b000e0194070804112023b047408e31230a0d6c432889305820e243df8f1485833b041dc820d076d010607087dd0bc2175c20085cf0fae101c2ee83a31d823a04722838725d221b491b91851c624d0476884e9053e53dc78782291b5e16f45d880410972077c03692c91c2d0a966e880fb212901960168e61000e016c15286ab0fb6173c3eb87d90bba3b0474082410d0e1f3c9828ee900ca394c7688043250606440d392730b2a38c41c284ab282646141de86351e1e217c91b84690f7a1ca44778829048626bc7e882db0b123c42152c00700b60a9403686ab249a1f3a152c00703073b041208e811dd239140cd93c880b73c2c0c1827900b509061208ec081ef03dc1528bf90dc2300a152c6e70dc6329a07bcca9180a1b94660405b9e16060c00380f704c6016c3e48dc480b7369c0168da51b5a1f743ed83f90802101c3bd835d06f6016c02fc0150f3a0e241d289d900bd03de0168e611e16060c003826301ee0a943e28f150f8a3c4c2038401074a00b41fc837b1d823a041ae838919190a963e48f0a81ef3c2c15285a901ee4ea42f085d70b9e177407a8dae854b3c2c36187db0d321f7444e41839e16060c3ed80070fba0054ad7805e83073c2c003802d07f2101c0c187c906f5060e0038f0b03061f1403482a505823a8c2358ec0858310041fc84770fb2327c2eb84070bba48cc2d68c971e2a1e9464582692a49060e3eb8007054a10041fc84770bae173c3ec84070bba16f43e286c5074e16c4414862d03063a8c1608c9f1916325c3d28f1485830bdc65c802d08160fe4160832505ce0b445ff42f78bba1f242e78591005a102c1fc87d91d460b0417382d106462fcc5fb8c0717fa54f45fc42e78fba1f5c33486fe858300b43ee840b07f21f5c1b582c10cd214bc1678062858300b420585e107f210042e782d10a7e0c74a84832317d1060e9d489cd1366060c5fa8c0306523a8a152c7c9005a3b04730824186ba3c4a11fc02d047e3964736835f1c4108fe71a835d06c238aa0c1c02d054a39546ec82ab1d59018e3ac870080bf1afc980404197361b8c5ce40079432060c0208315005a1f34003807d0501001e0c18041000e1f34031805f005a1f2c3e384c1134a0aa4122823f1bf23a3c4ac8e6e847f017c12284c1062a102c200830b005a1a0c35988ef048248dc11f8e50848b1ce478842418d06102c18a83f9005a0b3c03684c100be23bc47692370e524c3c8368245054a090416093b9250e37d400085b48583085c0168e6b1cda0b8c365876b1346239a122c40b062a0fe401682cf0fba1f5c3ae82450e024e6431a83831bfd0aa603683e3294d09162f085d70b9e17746d74241805a392473381ab2772529c6f840638082060c18a800700c609143e584c11b7612e4b0e8543005a010c4d982411cba39ec777873f0d6623bc47692370e524ee49878de11c2214ac96042418972010cb0e8315005a17842eb85cf0bba398474082410e7e1acc47788ed246e1ca49dc8e132c2636bc16d806705510a3e0168e61054e0902122c9cd09710906b0a84b880c701040c187cd0f961f1c2608f15134a17742eb85ad005a282447788ed246e1ca40318e5d1cf64ee4987906d1bc23844720803d00ce2442031d2890e520c540318e812c2639140d5935c847f4ee46ea418384ca36ec07f804081db175c20089ac80833a8c00380e1008211d43b387cb0f8e03b40c1823f04ee36ea11fc687005a0fe402c84d5005e136c78a8ee91da2017c788823f1c4e090c8368e1705b63914037833f247e209a11fc7d710da1ca491b88ed250e26bc14f83ff1e1d060e00a86870bae10043ec86b711de23b491b8729030626b4afc8bb100de))) (q (q (ReplayFast.packedGroup 6 0x18f432789b514a6264c4fc89d113ca293c0de86170686107c41188831495018e1ef806307f211da202c3d11b39018e40d83df08ee10ac0318953104a08244da406388ee018c208842708561014371864b0c8a18f43278959104a292c1048970880b27b46ce86c512ea29540dd821b043e209440787c5149e295ca928611020a0d0c44189d7122207d44cd410593fa1b8c4fd406380aa475c2158013004202fc21389a1020a018c2428fb501f643cc202853b07be367229dc4ef0ec614ec2b244058436429c10c908b0c96004c00d864f043e13ac04883dd21ae36743e4910906ba1f1402f917a80c7475c2158013004202fc325863d00361c04ada840501f6039433d8f2d0d26437c0318d9d01921d4a031c64b0c7a018a349d5b50a0a192c31e87010e5e018c10c90950cce00cc10d90a30026006c878868726ea26dc6ce467b8a0a1cbc322821b043a006c10c80210eb61d3c2948559061648a406d8ff51fe63f9c7f68ffb0d261e12202c5050e5e191410d801b04323e647d084050eb614a42ac8fb31f5648a432e868700761d5c7d644058c96191431e821b043a193c01082cd0e9a0c2c33d410580aa475c213842b1342004c01080bf0c9618f407c80ef080a1c04ada87170e9a04124dbc4c90ea70f740484105820a086c07c8fa5043a0c2c4db8fd48e2f191410d821d00360864010875b0e9e14a42ac830b2452036c7c18f8d1f123e047c38f910cba5212202c10501f2086c10c84851f3e3ea47e989b90ea615842b18505099213bc2758fe11f8e1a1c20283270e2d26e610d80f91f5208741858fe3136f0b8c4e8820912ad26b63c0904e934f269c7af81a11e81269e0d2819f207926964d28199033e40a24d2cf4103263d2a4d0c8250545265e0d2819920c90fae494892d03d620e4a8783eb08d9261e1fc918285470a8c4a2820d1409245693085e48547272410389c9135a24541518821103210644d09189071a203418a832d03fa265c4bf89872a26267a4d0c1fd129d2456151882113920f8c40c864b0c8a4f9c4dc891513da29544fe89d7075e203452b87250e22449248ac9c9040e272420c8821054626e49f3882513420c544b39333231248544068543122a27ec4e289f3283a27fa48ac91513d2274c8db8a44922b314c20c89a5122a11b41d789c3283a27724d0c821054620644b3838d8c9618f48c484350dfe5722151c82113920f8c40c864b0c7a086438089cd1b3a27844f593e713760a8c4ec89fb13521b8c86b908b0f920d7488442a38fa62064325863d0e02063432282a3101a0ebca9f89e913de270c4d387250e221b8c88342a3887e192c322821b04321f1486b9085214211b474890dd101a227c1c6953f112a1c9415190d9136e270438889a09377063410c89ed137627f421f83af0686435c842846d1d223a4c151929293c30c8c19489b6939b20844e4882507c6206410d8219062a0cfc40689cd0506023c00389eb00fa192c31e8701031a191410e864f043e070c30e93e708c2200c20794630b7a032c21d87bd0d1217fc99981d50a86028c083884b11462454222846d13c20ebc4fe8ce313e226a24e6c821104a0cfc40683150c9618f440c8701139206341f1821d043e09e436487c5036e06e400389cd13d6070c2308173081e10ec09d8a37147627d44d2891593de24544ff843f08d927d622289a508da27c44d383af135127c6371917b13ea1e9451649eb83fa262a4e6c21b043e4a8a4e4c825140926e6196880d2a7d120e371897c88f3120c23c49ad903228ea4d2c8a1124628a470789e09347086c009801b04324be46ce4965879a29324acc6c51b3924c68299092922b28541d789fe8b3305e42cc49138c3e554a488c0412a7d24362ab93328a83004c01080bf0a82030a481c9a713da1b8c4f448ff811e5282285c45b05220c3c0e08435081e0d2c1a6850b016202dc013471d8e3a201247ec555159123b618794f50971239e00b800d0181229e3479239271d22761a283c106f920ee28985c50af9200e23092668feb04348c1465f8c46197a3e8c4610e291ec618b92908ebf10ac2ff8f510ebe460a1f7d19d29660fba3d7c3df114d1e262b9817d0b611db600f80190cfd1d7eafb87131c11142e148830923a6142c167475987b606ca301c6db0c051d562ca8aa30b211c5630e9267002a16f225bd3a30ed6217c48987a887170e2c1c390a8811741841c49054810b022c042802680b3196c02c93c7096d1c4e04b804500291c3e8ce83f105751bae039922a8dbf49e42c1879a8d9b3cf47b946cb8c324caa35cc6d10136140a00ac015233d1ade00a95d68d6700549cb469b802a51da341c0152b9519fe00a95ba8cb300549734653802a5672099c015026518c600a87888c5f0054a7145d9802a4ca22dbc0152acd16d600a956c8b530054a744533802a3c82287c0152a39130600a92de828f00540a344b9802a4ce225ac01525c5102600a92d687ff00549bc43ef802a37ba1dec01512c90ede00a87b0871f00546e54371802a1baa1b7c0151d390db600a8e7c86d700543d74181802a060217bc015241d0b6600a92128583005496142a5802a4ab2147c0150ca5009e00a8026848348a431f8502844f1a0c318418394c62aac1018b1a81db15a4063c5f32849016e02184a680830ccca8240078306031c020805b000e) (ReplayFast.packedGroup 6 0x242c4a28619083224fc288c47b08fe153c37085111d7124f6481893d266626324afc903131924f640689450832240c4a8897b12da18744b0893d27ce257c43c88211bb6258cacc897292c308344a2490d863a4a42466c9030bee17d42f98a2312d624344c747178e2e23342cf4945904a281a4a1c943141650ac4b0493f90f2258a485c82112e5240e41281fd140d220e4078a0690f317ec90b484d870e42e240ac08f036d1f4631093f48f0b109c958475f98e6033c5e4475b85220fcc1a582d112ea011c01347578a36162c9284725867208b4a4b471788fe120442647158e8e242ca2245a9ab8216a2389c32d1b311ade30e84c10b791ace29495aa8d3710e46f94683a2a21674840467f886a0aea33dc3fb23b519d648389092326248ca6340138026266a329c0131325193e0098712810b004c042464b80261f42322c0130e29142e009850a87df004c1f7463d80261d7a318c0130ce9005600980148c5f004c35b45d980261aca2dbc0130d35013e009804e8b6b004c34145418026471a299c0130ca504ce00981328a1f004c31844c1802618ba25cc0130bb1121600985b68907004c2da43c380260f0a239c0130a6511c6009850e880b004c26041478026051a1dbc01309710e8e00983b686e3004c1b8436f80260dba1b6c01306d90dae009836a871f004c73241818026060217bc01305ed0b6600982d886c3004c1c742a38026398a147c013051d009e009802680c30184969410583a607541f880638b9216f202fc7b31ff9004e1b082a30026018c312805f020a29a21b0c36105450e36227887886c3018c502401385460d8400989a11106514c4d1436180c6283c02f810500c629a202fc013071a017a177c5ff1fa1018e00980630cf60e32082c01302090a8e1518a0507be0a8c502801300c610a423b8457104a1d5a10ed5d52b4e0dfa10cc28905dd008637191988027004c19e80210431086e2f693eb1c1d08665188821002728dc009875b1475004e009821d0eb60e8c1038967086a08641038967041a2684a298944843320a424287168043084c502401386c2070410e833f0eb60c5400980410fb2118c8eb84110f0a26ac50786e30bda15541d0919912561c2c469931d141a006e307862680270d8410e85ff0436004c00d8219004226841ec84310cfe150495d87c905060244486893e87470874502436187460876239875b0c96191431e8471080a0ccc241821d23ae1c9419b870106c225fc4cf94d512f90d862eb836089071d6c325863d09063c3419b87008907070c241840586660774238864b0c8a18f432794d7135207fc4d788150c96191439280cf03e2240c8eb81c1080a386a481c9031c3926be067864f0c7a192c0ee864529ae39c410e91d70e4a294c3888e1c935320940ff89d089070cdc2414541886204e42a094429337181416c919a8c0f181c3f8499381aa034c013862f2add260eb048284873f4d6c91d93a287370e7c1cd840e890f121c2de47038c8e1c0a06bc06f1306035a4c5c4c92789260e06d81e52ba125e604d851f24c525d619891d292e310e4ae9496f802200340c5482b8236073a2d4c82b1f5d0f0e1e185a8871b1d6c1c647af88aa1eba154c4e50551020632b808092bb0ec4a94494b8d0226ba47bc5d3129519ee19e867a8e971d2cac94599879e16623c4c6210f111c76231871c8edb00443b646b98bf223da1ffc3fd07fd149629286b88d9f0fe436740578436015a4adc6f11e01256627291ba86b3106c1ac42a185560a821f4d4b3266d0d061f4834092af0c6c9fd4147a706051a1b7c45b06dd254e8f8949c8b53116c2d4468388621a0a4a7c4231d31252e2ef8e688f330f5c3cc43ff88160ffa37bd3d12895087e14886f6843b087410f87d908b2103a488c463081d240e3888a3e91070f644d0475b8eb620643c2c21314610d961d7834306c91d8e3c891ce8eb7206c502475792de08240ff894e8e9f184447847178e2e260c10989928e2f07fc0fe8a0e880b255c4b8871112f10e8e1518a04871717f44044361804248f2151c20712cd04161f1895880bf018c10d80130036087c10c80210e9e0f8c6ce95af0d8a0e2c02f87c90cfe57541bf81a707461d5c3e2808a80bf1d3c1f18d9d0f8a1f2403182a30e9e0f8c6ce86c5071656bc10d805f034e0ea4045821313f1017e02f806305461d3c1f18d9d0d8a0e2ca2788290e2e0d8420283af0209101610989e486c3192c31e87010432436c818908521ae0d84481405f80c60a8c3a783e31b3a1b141c5821b043e08643e4805f0b5626c43ab875b075e101486d475b92b6082c4f2405f8e9e0f8c6ce87c500c60a8c3a783e31b3a1b141c595af0436017c0d383a901161d5e103895c80bf3674325821b0c9e087c10c9031205e40ec81590390b560e2402f845d13b11d3e3a783d913451d3e03182a3041a1d3a3a9c34328151d3e109894a8e2f086c10f845f2a4912160e184848d270ba417290a2890b1f6423291d6820b26a4325863d04321c04082910921160d7486b440586c242121c5c9e114220c9c4d54063843e086403183f1090a0f541bd87c90809022e349838b0116416a1c5c39107164282349d0dd0716418216fd193112a0b7c3fd467b87be256229dc5ed2bc51216242806308ae262a242c1ff10362684031845508a6116422b864b0c8a)) (q (ReplayFast.packedGroup 6 0x84c6844917886a562227dcd0909f635b22dcc42106070c0c48b44fb84122ce40ff84fb0b7126162be92048b73203c4c289b7240a028c41185b8930b21844c289c78c124814ab89353016604b44e2c4b9280215f24c2c823101e1c144c2856101be25248b589b11add13ee27d89c396f646245dc880f17b626844118bd893431534370874e89f721848c489a1115e203c41184fb18d2356c6a88d5d1946270645c91e31c1d26864d79443027225fe05889a089f725246378d6f1ae6113c4bf406389f6018a4dec00b00c526ee21591ea857b1824902957126a602cc09684b913350ade15b82bd081d26e611682830f920dfa4dbcb7b177221a45b449b58c82191c393c7271ff926c637086e3184926be09b80b72bf521864308ac49357062c4a9810d243d26a63ed925293470ca46b7464b8bfe192a44cc1fd17892186106886080c7018c44c463380c618ca005c063001520b6031882c90c32b144308203167126761938af893271c441f2c6e10a9e0c848d8874507ce0f948d0494f86320a244a74861932607dc5e245b997b62f645bd8b6908461b8ca18886103d616e449487e693330cdc4a646a397b62f645dc8b7b0bea54b2278c4f10d46415a4cad3bb105e487a4c9c9890c7a34221acc9230fa6222494785bf06b1087e198821e931f110463f498d876e53fa4c4cd6d041e2b124c2c5550a9a356a4c0c3452ae525fe308944092e7037c885496d88c2200c2de8169076d25a622e86b7012e499a4afd44f0c9e47d23adc3710eb5253622983c50d8d251e38889129287044c03a818a927b0db4187491388320c7c8d848cb8d46232a031c063041225b2465d20b098e231603981ee91771edc3d6828e8fe31be43f8488382e6244a23ec4570c4211f4081481f8106009a3e8c1750af91c5e2e9856f027e1a5e1db919c8b3f01cca14957a8afb02cc05c80268977075c1f89462828b0514a274481875e193223fc097036250d401e802688f702140dc438d8c423b4c2b58605038205148cd91830b2607543c983f107f2127c36f85bd013606020a2c6210ad604d40a2838d1cb6060401384bb0fa10e36310856b0c0a07040f4919d0e1e0604200930c85db0a241c6406380c625a4176896d090228bc10789470c2207fc2be8dfd28c60fc40eb82130bda11ec23f8a0b1332276ca2193830146167c34b8a008b3f1534500457d8bda11ec23f8213130a22bc4c7899913024e0ca2189890146167a240c481103628f2240c48112da281c108894689031c5c176896d12d2018c51786111106046c09d81ff090237f4503448188f612044ce898f0bd215f446388dd103e189a441d44f14791c5e109896c8a271884081845723ea513c23ec64f0b790bb60318a4111060bb410981fd041a29244ca866f129906a60b981390eb1018e4b4896d1326287c4bf899300c606442a6944f023647d4051893d0426206c4a14063931a0bb451981a900c6268c50f860f2bf6028c23d847f0b3d06a603189a308f611fc08d813b027211f40d480a312da183c2898a230b3f153434b451392da183c4d1847b090215f446388dd12be189c2a689de88fb25b409d813908fa046c4d185130426282a289c60f08f612042be88c711ba153431341a9827204ec03181a908fb288c4cc89de835304e409d82ed0352290c4cc89e6835347ec2e4813b0c1e15340d481ff0c1e25cc4c741a985da115c2de815503521c5c3638ef90ece1582031c2ed08f6120423e8a2714a2153430785eb0a26046c09d8a470afa24f446280a30156232c4de859f086a055410981ff0576284c031899c8a270bb452885132bf6084c509451385da29442f5860f0a9a11ec240847d08fe028c28988bb1196167c0aa821303fe284c4bb899c93470bb42f685f51449268625c8976932725fc4c9896d03fe2684457896d133e084c4c2499f8276075cab8899e934328ac51e93831332278a4cfd44b07e602cc99184b9004e0fc4a1a81e6933711841db81e6933317cc4af4993903626361768a330426281a4bfc97f128d1a5e34b862680c7115c03146978d2e144a4bfc20f12d9207e4c2881f0aaa266238bc7d30e2d25f616c92f087df10ac22b83ee92f71304344497788ae018c9a949738bd211ec24095fb023615f498c862692db0bb45194945a0a247d4a27864f26c924f623d848108fe24f238bc5f50e2d24f62f888bf8a2622fc2be42ed85da251238bc48108fa1c5a485c61924e1144617b80270946164a176c82105d90e2e00385e485db0bb4106894685db28e4485880d14820ca430e91ab0a220e2c2228a1f13ee206451e841912da227c8c9887f1bb628bca31817328ca24f4230926d019628ac4e591b70e22278c3fb82ed07b60e241c8906692db11b410383af12d24e0c4f1496b897e48ac31a800d0951259e25486b8927b51940b992710ad624f24b1c6a30705192e21a91870162460c05b864a92c3129c252800d2721257e23d84811c1e1e0494e451192161444282838b1042081c4b989518abe4cca49fcfb7127b16bc3db8382921707f44c649038086271a1c5c38b0ab628e41c58557128a287c288c511103228f2466c5ff086a461c32791828a2310642fa85108717240c4c68903119a242c1c5899d266625da485c207128923364a28207119a242c999895e921717e4481880912a12336466893d05de) (q (ReplayFast.packedGroup 6 0xa1254dc63526ed177e2ef8a68860f0c1c54a91670e7245aa54ac7350e7e45a2166c56305992a3e0e292308da31b4437f4a75a40629d42d94a7ba08a3dac0ca907694e71f1427a49fd8ad627f2534c5dd2a96103a050c027044a02824f2c29313c9298e20f841d164d295e6648cc5091a330a52ac5551a1929065208ba494a715ac2d6807724e12946222843f173d293e33482808e9f15543a74a4b863a2c1a524c54d1659291e2b59474948b17bc2f48b369487086c6874a41819e315251fc5b10b5a05dc4594a3da06a15e4870493f82e6188449f4a3b8aa215546974a3980864bf23f8c2f70b291e360e2947e886f10dc3c687f0940f281c05a8026946f0f5c74449118fb20a444884a358f361f3a519c2d505a6012c1604a3180de4862517c435230528b67fe93cd03dd28760bb816d143928ae18e8329152928a604f8502944f0a0c9db84f4944b08b419c918a94471b841908744943f15542a68d00943b08948fa4a0f8f6e283a50dd2f324ee166237dc6fb1c5d28662e593928df750249f246f18df61bc41474a07940e009a4dcc3d91371285e2aa854d1a9528563df87c706f9284e01694a288971114227844a940302c450047618ec21592508d251007e13d2360c6bd0d820a3a507c7ad0f7e2812506c5710b61282e12085e49413107c3f24a0785824cea500c0b703011de6148832d14011be64b886f90dde22ec3bc828e940b1c1c4b8427d879a09f23bcc5710ef1280621a940c93ff0ebc67149df82ee277a112c0b1044927f621a85cb0ae619fc8c180b7029d27ee036954293f315346a749f79a0633ec7078c9093eb0a4419682ce93e70ff4a5982c093e31884230919d0b7a05f41db49ef8a9a33e24f6c9231c1e341a178c177280107460e882f113d708241b4c1ff15c90bc60e882f106d21ebcacf42f186d222dc17849e9804e50bc3e388f093bf05b4013475982da04b40d9436985e2074410781ff0eb20da4539918903fe083c53b8625101e206c5408a7f134240021b4d4b106d12706160840e8eb307fc10781d114f20bc440d82f1104622bc40781ff231207443ac8bbf16ea2ef45e08b8713822eda3acc1d105e2203c411875891e3009c04294548eb307fc5e581ff16ee2f244d08bcc86d304e480d94430162009c0bb875885e307fc1098ba503a3070c310946d05e210d48c481d108c20a448ce85bd01a6257c0c080b72962074c33f804b0b9e0b3c16b840f06624cf49e741d1841e277c0e88dfd101e2b320e8c20f13be0bc4308862108ae16f40be94b3020637f42899189086a070c4118acb13d252c416093d123f657ec2e7840f06d2209c36d8a9303a223c456449e99bfa46244f48a9b1542268454749e99bfa2a4c31083ef1bfa46244f48abf13422b424f4cdfd1c1e24848c989e791722b224f2c0b10142173433f475387621d4a4efd25d13be0bc24f1c91728ca05cc2d987891f6e01cc2e58027012e19fa4f0c073004d277e48b946502e618841f1948f036e55ec096808f004e025c33f85cb0b5e4f742d849dd886a503a178c2f108c2518c4edc2090e47083c53342f1aa5629643378173042608245948b010c220f8c17881b7164a023c2aa88b913b624e43918b2093b705cc31093f527ba49c2178c17307c606dc04494652af606cca3183fd07e20ce406d801f012e18c48e5848505e205424ecc209163d274610489c984262c7a2f1c5e327f20dfa4e1c22d23960b4c3f593568e07043c9e789710c721c0a4dec6170a9e23c24dbc9471363206c27d49a3803200340a7499da04203a47bc498f81d23d6a4a3c9c9103213ea2c0c58112e1250e4a18308844b02dc0134223844608944de42b381561b9415941158ee604542ba47078df21bbc14744fb9ae213ec4128707128d218636283e32a691c1e41084fb90c213ec4e48707186e0c9c4118d8a90c3272441189c910c213ec383899d131e0c5422a83dd0d8e268a4c7c4fb0e0e26c4104898e9363272443084fb062a10ac8ef499d9046267463e832717d9267619083191871263e4ce8b4e8e0f272427d8861131e1c1c5a68429062a477c0f88bd68e0f263c4e484fb10c21c1c4d1c1ff04122ba24c7cd6d10c2272445b89c9131e07fc4e1498f90c2272427d8707862a1c1a4a4c461052210d448b848713360edc25c94b92339121e0b4812d090d251e27d89a31a1113ee27d8d70918317ec314855707152266034818e8ceb10a446044fb89f6209443084fb0cea3424103894711321874230919d0b7a034c25c95711671251e1038947104235ba4a3cb3911321874230919d01a616f425c93e70832514c32581371362487c0518d47195a337c6158eb9075e0faa33ac675104213ea351c3f127a119d633a8d09040e2ce22c0c77b0b0119d64e884fb10c217fc351833f1a1210644c781fd128e037c4a48bc5101230ac6b785430dc6441c3a291990a5e19d42f9944b1b01251e4db88090a86251c4ec8c7d10d2356a4ecc543136227644348c6e93b3263c20c8c691aba1c444e9c6750e89251e5f68c391876251c61246a3a8a617fc8c483610cfe005c00c80a313a607f4351880902de157c4ebc0852b0d274e62c8d1b192e347467e87112b19274640684fb9ada082427d8b38939b04fc0d944fb90c2272423489bb09f5272e4cd85d3025a4d324e4c9c91ad9263e222898e9393) (ReplayFast.packedGroup 6 0x30de4118bb9880a2e1e1098c92969315546584b1ba9b657d2560c4050d2925ee4bd89d9a94a4d42038c07128bd262646593691ff910164c4880f0809059e57b8167167d101620289890426188c23293df13b11016202880f1311296604e80268c83082432049c184122cda202c9890c4611940e1936520a252cc5c39555080a062c9b6843114b11016468840514b1197e18d865e93132624109820913822ae45a08ab91046115c40d8dfd136e47741e98b1b0c822a9c92f8ac096374e3c13691ac9583183c5a4862695730f4c8d993830272510c60285c914cf221ca644a6194c2189a4e0cb1f07b60c449c18c0514ce27046944a67835251ac9c183db062230140d484fb02723a542e491ab14c210c40eb93832b8627bc3134a6191b623748c989231bb62c6c66249898412084c530881b131129864c4820f14c22ae4305951f102e1b6c3a78ab493134844107898914ce208c5608abd159626845644ac1a3122b2c5438ac914df1b8c3a74989884e18945378add104617b456d85551582006c4c44ac18aaa237446f8923106e0e84546918915822ee4511498993122d3e3d588d0954f22e459e47ab8c124d4c23e82ba853b178414e472787422a9a34ac20f1539197e30887110dca50fa20acb4f16590c7e18b831e855b105418b82ac85270a4c99d46418aaa2cf21b5d4db25810a56828816926ca19bc31187d9038618244cf865f013e17942ba86410c8e1eac4058726847310bc1ed81c308ba0d1434a8239052a0daa602c13928863a5405b80b10b9212e40f49517035d221e8d181b890ef082459f4363a06e0d6c1af908b28a244221abc343083622841ab888706c51446300851086af1f4c44f88a1112a248ca7e4355a5b218d48f642af82d6549a0dac3cf03690a8614486e30fa60abc1aa82a118090abe3e9887706ae53c4157411987e604624b2c50f12c930ae61581a1034a3d0a615cf61033e40fa612d0cb1ed5303602684a886970d2c0989402956f188455b4c09981206940cd8f4c98133d8c0cc9066980f0f3c9704c05863650ea5fecbfd1af12ffe5eb828e97fb1c4463842998532479a5fcc1b717ef131c3e740fd882a03f249fc93f28c92fce44388a10f610d6620c83af06b25772452c44511492fc62fa93da97db117caa84beb825e06e22a3c7c526c504f602680148257151c095412f825e04f401348cd958e209446647158e220c8438a4be9819e1ff25edd1e31c85297e20f842514bd21766ed885d089123364668821158d244ea57942c919b2af45578ac717d22b247de8913119a11845494913901a153c5dc891317b5233630e92670b7a23341c04be9958e3ef45648aaf157a2f6c54384191d7224a441b81eb10961b8419488691526200c2a780cb0e921aac05582b107d6041c11083ad00fa0a0c17a828697b7206456540fd81fa50c25ecc7110dd103f607e87b095f3188457c40e58bea1b844c980e527d12f5e22d8247079a0dacaa343f587ea0a5c95d4ab197722a4a092ca611562049454c4bb98e222b32548c32114562a425b4c711152522262fa888882b7376c0ad8b6886eb0dd414b802682b3056c0ac8b90863f0c7c57e4b878c4611949d2936496f71de4329871296d31e944674ad990361c1253cd47123fa513a535c60f1ae523460fa8a6a8f4f23441d041f58a9a083c0fa8213101e2aba0fac1f5041e1e9c5668213041218445578a670a26238456547a783a22a1a0fdc6e51a4907d60fa81fb14f10806246913883eb08040fd8aaf0f4e07ec3d781f49517012c140471b866a1c6ca754a7796da1b9c5f14211848e0a0a102c45b256107ee10881fb040902b601680ac840b2e943d387af040a07ec57247a7a4ba203c3d38a6b841e2af252dc1ff041e29da3d3c7a711a7083c54947a796f6497452d820f0f4e040c0658acd0a26074446988b9126e220410c89931515234e56c886915111e9e1078acd0c22083c5bd81d116d21e9c461c6251235145e2f588d31186145a52dc20f159a2dec107861103a2296c53587a78a961e9a5bdc82324b92da60ff8a7094b7082452d41f583ea299a5adc6e516b52d3e2a58b3c969b033c5e54a95815656da349c45707be1b1a171cbe3285a2db2170c2e10d263fdc1718fee94d31b843728b6e94271b843728c0c815302a40558af685c343d486282e1202d028616080a085670c9c159483d907a29a23a0c7411529146621a851886eb0dd45094b39885e506a4eec3d713b929461f1918090c30ce44304219863608623c2c4530f091ade22e86b69207110c52848f789c2240a389c2910e251b7e2ee88f68cef19dc36f42a18fa60a821f5c41507d523b623088ec828f07040a34b23888211142218b8291131b844444b1b999e50b460441218242325257cc1810b791ec620a87b0956f06040f44a6998220c641938c5c94c71c446864501a65a1e54147429b8a020a6a4e0cc1b10d2341241ec329063a0c8c5f84775a29645a42669134882f105c5318ab680b3136c02c475b8f8e16c2056c2910159142e534883c869b1dd44e04251a47237ec16840ad84a20d34056840e804b0cbc01282510a150d361a682530eb520f63ec883c95d3172495745198a320892568c043007e164a2f1c22d0bc52b162a68ca0947b28f487f4abf8fb61bc43674aab83721ac427a4aa3a74e16b2550c07100ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x84c1058405077e2c7c6fe8b2f16a6153430882ac877f084c0b3860f163e2cb440d8af7167e2924470420b80460efc1098167163e108c40d8823082a082a211c01b161d0f561d788a4855b37f410d881b16a1059e5228209166e059c0dac80b100e203c33784fb0c1e006c20b83d50c82086a0b3cb37036a208c0b3420b84362cfa0b3c1b51bfa26c40da860f1036059a0dac375036a251c1059463087a05cca32801b082e184440b83d51c1e1e0410d8921124e150c8c988c90ff21e747db878914320ad42b3857b0afe122c08d847f0a71082e0da8947004651b415641b58036105c1ba86110ad2154410591ab28ce05c42e485d5102e0f5410d8e0f0f02031c2a18927023623242bd848b0a72025c05f803d0369105e1098b0c87ab084c593420b8e9e0f546ed87a5126624d449188351c72055420b84051c1e205c584820b164d105e2a1801b08c2108c36d86f5082e1f9c43b455186ea184432086270e9e236c0b891930aa21e740fa83cf28b1154631d8b1e8787390c6bd43259a1e03b4684420b926624ec49188391c1e082c58c83af0f610c7e59e821915ed0ab658f840518a62d040fa893b10720ab418f8324855b104c23683af162507d65538b02803707d400d85ef0bda0ab476983c3041e206c53643c383ea4972156c1f5003617a42f6925d1036083c56941f5803617bc2f685e706a646cc0ff81f5080a2b8440d8aee83eb006c2f391b303ea223c57041f58d2e006c2f391b31489006e00d81f524b9082e57f820b183107d600d81ff06a61e9c18893830786276c1568501158207d4307855111ba1c9c3134551a3fe084c5d6894f16c114069c1944328ae052c09c83db0e4214044aa43c3a706510c8d985c907b60d4c2028461233a468c5f542ad83fe006c3d3938313b60d4c46981f515820f0c308944328ae052c05181391da610c41ed893d113a4df4528877b04422ec42a8862711ba47fc463938d0559276e1098ba2855b2d9c1568ba6927b166c4aa48d38f4e1c849c1944328ae052c09c83db12aa1e9ca21938307b604e40dc91a3062210c400d932d066a189441447a780360d4c57084050d2e1e9c62593f30c5d1a5e3cb93f30d2d1e9e00d835315c210142309463192a0dd44a383db07aa376c3d28935106a270471c815503ce034c06a8c908e9f183c46983d48e4f084c4f744238b7a2ba463743d584262c421e1c213175d0dd610482131651006e407882306a6108c5e9874f084e24f45a789b710360dd4107801a86eb0f540e18455084e0d1496a83c30eda0dd200dc8fd00360efc31388db11ba464c4918a831bb61c9c554401b95b62b7454687a7003524f621189da8e9f3e6c211c42706a6108c8f5840488471d3c0ff835313d604e49c195fb0146203c4118423158229bc5de830316c5108e3d789ea8043108c010474f87a624f409c91b3270657ec2e48a67127a4e0c0ff8311177e0d4c407882317ce2f8c534874f0f5e2b0249ec81b10ed1c6e1048afe87ff095c99742e385c62ef219ac33529021c6c1ff836d127a0c341fd825b06f11c8609c843103820d1422d8c69113914061ed932d0f664c74390871f08e61404a7d87ce82cf19040b38b3c992f17b42f78afe952b2a54ad48b6297d7034c06a8bea992b0d140b883c1297e519c0698c91825e06ca56ad19d052e2b52020c041050d24f619a893c8d2f1184a0c89d50d2d323604786c923f21f3c57884ac98ff34146ed8cc4949308245244a6b8c121c242da43bf8c2229aa1bac42708c2070c1a29423077e0deca8583748927150c2498a3a9287250c2074c7d89a64532639cf7d1e9616747b44c6f83ce16f412a941495d350540248ae898d34b541e14c4b8f2a1e2c3df8c4a95072a0c6ed8a8c846708cca4a4c67a0ee16748a34c63a1f6318c39a873922dd318e8bb873f22e1316689f859d20d1250e2018942989711cc7fe46638cc653da61dc07713112f6614b933a97a707d456084052b3e07fc407820f1502499440d8ed317a62f144118a7c978b183c2aa852d29252bc631c86350f79068e0d18f4a8da71b4c3804adf8d920a1a15cc5ed167d07d60fa840503fe2f120facbd91582101415c882303fe07440fa880f04122b7a0fac1d10a0a07d42f583112886028c4078a6f17c62f9c53493e895bf2b7c5788aed089e197a537c86916da26845b842b983fe2f645608405057207444078c3b16c62f0440d8823177e29bc5de4c3ba70630e61048ae4923730e45e648d18c9e06da15ccbd91582101441188d1103618940e882b91876246c625920501460c0a625c20f14e10c0e144831b06060e8261dc20f14fd30e63888bc8986f028c1564bd984262f625e9c5ed0bd22f4a335c66b0f9d2f662028bb983fe2e925a4c6e308462f62583c71105d92b0620281ff16ed0ade8d985cf027207041e9842708a60d1441f82b726f90c965798325160d234e2968dda880b084c20288d3188a315455c820916052966aaa8a5891a71014469434d8386245c21a8487235652cca6e89f3069a074c2078ffd279e202c97f440595822d2410984050cea324a3bbc77706a12d265608bb9080a30dc5a48209161d2d2640d84570c4a10ac4e3870501ee30e42e4935323f64adc5a4856128ae52ac80a81a701d23db261cc4570b7a18945a4856127a23f4cafd80f5034e3db24e2c0b31389) (ReplayFast.packedGroup 6 0x3ff42a1846514760d54778900283eb3ff423286230e3a11c41538a3a83df07d402081ef00360c9421d905108ca1f640e18f55275907d602081ef11960c94405801b0876010423286230fb2059c31290510c02070c0b781691eaa07d496a840f0bb60a5c17b84b90946165c3e094f72a9e14dc01e958a83df0c9402089b702ce006c31283a110163ff421d84650fb2070c1aa833f107a4bfc14e83bf03de0ae4aaa94db06a209541e783a92a9e093c27e8964877f05c4a8c429d881e0a7436b954e874301047fe816708e20efc3174325900e010215cca2d0ac6439487b859d20b907d630085e509fe1442020c04103ea37f44d841f582ce01044a384bb13a1010602081f50572006c0b388af170e04ec1928213198e512c09d81d707e20fcc99183a102aa18141a18395075a06e48d1919d0ba6164c064831e87ab0d0c1d78394874311fc0f343758276294218fc13b0c0a3e142c987932bb10ae60208167115e084c68841f582ce267c020c9d11046059c3128041285622bc414404184122cf402089d11036059c5a083e1142e0c7c58981712356519c0db85d30b92032c03e81f505722bd438d899315e50ae619382b91092041c0548b2c863f2d042118ddb1266248c15c8af52a6e1c6a15cc92307422cfa0fac1b715a204c2020c167133e0824020413f864e2c1a020c9c907c2206c0b380410036189409f831f162605c48d594670262175412a954f0db62d0415c8af708362cfc3f38921232607d218fc405161605c409842a78932180475087170b210a8e2638a72808308240b386250846010458182a308ae206c1f08ef1168204fc6ed8933126e248c440831f233a174c1ba93510ef612e497a81a7054d0dd61ba8c9714122bfa1bac53b167d0c7e065831e854f1804312919d0ba6164429984a12a9e1b4c99d42a3907a2c7c20983d506e901060b38423070a166c00d8625082a206c1f0813f02620104249945105462bda098c99b026206ca151c49308c218940b48689076e467429c85d3241a158c51d909506660a8c1ad911d054e434a151d047054e40ca020c62502ce10541f0813f08c2206c2118601003606dc0dc816f02d212e41db8bd909fe46742e9853328a20a8c29c85370ac61b2402045398666198a299c01b2bd6126c24c852b14764254299835d200a03a47ae45339ee203a480c413f801e003409f84a30b6e14cc2b1803d269110560b38385003610543c7843b0a7215444cd813107c606ca2a8c461038605a425c83b70ee22b5229cc01b02ce1e3c21d879308c218040e18625001e0044006813f094614443b885db25aa1c0429b8a510ac510560b383850b360efc20a84938926266c098856f25e9124e23081690d120edc97a84878ba6467220ac167077e10544cd8131036110560b383bf08c2108c1a1801b02aa05a425c83b717b2467424985d32bd6126c2959095082a0e541ba441586ba458a1dfc13f0946165a18bc56b127d06d620983d482cf06d40b3880f077d059e0b381b50cde26dc3078295128a203c4058a17062e086c29c4317836a203c00d8b86852b046414a41b5882a121c18b81b50aa215ec4118c6d089e30a46a2865f1acd15ee0da83be8aa3362461a8d5910d231ea243c167036a271c1df4415836a206c1dfc2131a0d0c5e0da81670232008c4db801b057a355c6b583171956107c1568213077e341c4118cdd1bb624cc49187e72a6e30ca1dfc119137633ea18bc1b502ce006c6b482bd82320efa0dac167036a0af418b8487082a26dc0b3946528c60fc495b85cb28da37f422584050c223edc3ce87f91266248c70785398426343a20ac415142e084c41189ee882b101430885e90c4e086c46d91931bb633948d5817108ba519c1e785c906d64adc8fd83f3082a190c1d3448782ce0af434d9465136e513c08d91f5062e06d440d87270ad218442f486250c4e2374463857f0ef625c440b9569238220f48774317857a06d418b8167004626dc30885e9090e0ab410985391046285c313821b11b6464c6ed8ce48a7318444f78a60855b46ac0b883cf055a172409b957703a9121e0b3861100362b1431388dd124626ec00d8213193a27dca168bf4864b0f3cab5431782ce0af400d83be857b059c3048119057a5194a31955507e20aec2be806707c647da15ec2bd02ce55c410983170856481422b848713890c5e08c8405062e0c9220ac61114850c5e08d81192ae218249a5918301660fc425c81e72956019c1f181ae857b059cab881b5289e47d409680b30afa12e415e89b728ca019c039942923ed0af630885690426513c08d91f5023217a440d8817107a0cfc52a862711ba231c2bf877b12e214bc8774119aae204640b4898d09710466230899b0b7a04b424385d3023106d60b382bd042606d46fe94650046341460d8c610d3621a469441b5857a059c4db860f036a101418b89f908290c5e1098316836b183c00d89f9077e06d420ac21b1afd0efe23081c30fae513ca3891f5090610e40618297081e205c38142bd82ce182415e946528c6008caaa83f105760d962be83e32af50af630489b70ad2084c15e8405062e34446bf9353018f046c06343179036344215ec2bd1a210ab68d581711395082e144831708260ebc5f987b106ca22843bd91ff290625c20dac01b1969059e1048b37041206d44e0820902ce)) (q (ReplayFast.packedGroup 6 0x15147ff42098412083c40d82088427006c6bc420f901e35fa104cd11101a07fe685801b8426006a0e8c3db045a277419c86c527de1962020c7bb264d006e10480410e46006c3d781d08037074412980411046083c0ff847b0436462490280a300362a4c47e87df09f6183c2f6852d13cd006e00d8a9715b60c0c546421b87962a4c56480e5157907fe10788c30fbe3e8c2db918914b6039400d81ff150107461078041155d04966098d151082315a020c1250082105c1b44041824a094c3ef804103a213ec90a89172312086c1a6840504aa046c07682cb1a8a1f7c02081d109f6208c1b68933124654dc6b3436d8886359c6ed80e518990b2e1a682b782e20f1c8d585c923f627640db425592fe57ea10dc1250a9601048c4812504a607fc10d88230aa9086e0ff804123121f7c0e884fb0bda006c10d8bc116ea2f144118bbc843707fc02092150036086c5ea8b791342208c5e8421b904617b43ef804103a213ec307862711b6464c10d81ff0036095415b82cb17ca376c67142cb83fe17b43ef804103a213ec307862711b6464c00d821b04aa510c46f883711ba248c56086e114460c84946870b0e921dec3558885057e0b2c631434f88c2079c2de80d301aa174c2e487f0824b094c58f87df0082074427d860f0bda006c90a9189069e25241d483bf03fe1534092434f8082462490a87df03a213ec5dc840513de0d3a092c21b0c4e049446d919329190d3e10d8d0684a7094c40b88231a1d094e129834f167e0db41078aca86db18440209215231207446ab89b706da152c50b862711b60dc48c983c3190d0dc65e28c7486db01040e889b7231248546ab8d2507420d345e28c5e869f206c1298b1f041e2abca27811b23ea028ca3881ff0c22010490a812d231207440588a1f136e0d3c1a695c31a1a2f1462a434fab86006c5d1834f0c4e236c8c9948d079e02121a6c9490081094e00d8d7f10360d32098c3cf02e2273409842058646310a092c949052210d40e08517170a04e41e0937d005a0812056c29108b626a41b683310522116c4d4812504a602b41b882d08a9722dc0204517865e20fa278c1710d7511ee6fe84f08887006c6b544178cea01021e5c01b15990d3600d8d10846f048458f401b9016006a095c435044a474a00dc34d0fb2105c00d812b0386188c232840520a24d9446a91b910ea0edc0e8818b07b6312c11b412b882e203c10986250b56006cacf94430162028c0e889470c1e0c448c4842f0886355c09c83cb07420ea41df86e10a96189c28b83db11ba24ac45e87e102561dec5d8876d08f5105e109834d101e105c2ea85e30082083c54c45e3869a10144a486948bab0d3440785d4882f082420b45d5842607fc5c2434d842608241a6421b8c1e086a1a6c80f069a2c7a2e1cb4d17011706191832916d9110e0eb959e869b084c407834d03a20104908434d901e110c1a692108887203c4a3860f2b3e01048c4921513de0ea410d880707410d36232862306a61f64020894906990f2e0ff8baa849b0ca41918a8882eb0f2c157822502ea0932192c443064916de02085b703fe29c453e830310d2028c9028a5a8b6f07fc53f448787c6075c09d899f28960fc40dc91812346121c18f45a9abc2529a2aac5550a9a2ef2092c33123c90486092857f0241162e9158f4900e6079a2bfc11f02462c8218fc31f289515ee4918855084a26fc0e786db01464e1a1d1c6d9074515465bf8b8111122dd22a2ca631a2114ee2258c61088e3342097c01f025d14e65318c54825f0f5c0978b3885bf113c3ea82de882b277c20a4481972a12045e145378dc20ebc9ed4533878226020adc61302b50e363978a90828b05141c6448f891e4a5a180c4130601149e7698a6a89e310ac5a744a38c722f5a249c42b0f5511c65608c46822f045c3bb4293816a0a4a17bc5270ead0a9e508814e83eb10bc2f1404183fe01020f7c5a92129021604291a5004d010602081f503de22bc61c429d92460bda0f7c1ff03de07fc153849303fe01045e484a3053a01040fa880f0bd215541938021052e1ebc0fa429d88e20a72251c1ff008230e2249c82303e9123e0ff95ee88e3206c0fa4409a16644dc974906886a30d44204442391a206e220ac3e1036d0efe0ff8ba2875307fc5d343a183fe2eb20fdc6e703f50d3e5d3834f17410d5609d856b063e4bc21a7c5eb0a8a12341a788dd0c4e170c2e088be869f22f4463883a8697277cac3432588822e02180c43f2a290bde5fd8e0f18510ae6295859283eb07fc10981f4854f01045e1429d80822f2a14bc91b16ed05ae0b5834a84ab2e345c788b91581093e3858bec83eb01045d241ef80822d920e2c151038a162a0b3c3cf2b2a116c157802680830104407804108ca188c0b381ef0dee27420f7c04102ce07bc09d862f2896012412a41ef8082202c0b38041110607bc50b86250ac207d406a816700360c9421d80411312093c04780d501a60bdc23287d9038606e4a3494b7093e12741808027069e11ca127c0d502ce034c17b8041049e18bc02182558b2e1efc2388ffc849f03540b380d305ee06e43e695ad2b6507d69b2804083df010440781670082188c23281f5110607ba0fad44b02324f420f7c16700820c940f781f51016150c51d849909e2123c3e0874b1d9107d60f783250082202c0b3804103ea) (ReplayFast.packedGroup 6 0x17cc0728b49019904960388105235617248d980a4820b006cac040cd994a3002052c01b195d01c6052807127ce18f40668209101a2084105883d027e04ec62b8c7b036a3132066c071014a18f49f3859b019a04140928175104220f409f813b1ad606d466e425598661b8c3708c2282eb0494082859b014a05d403880cd0c7a4f9c410883d1c1e46dc4908ce32326524c6734125820a166c052817500e2033431e88212666150c104813f027634643098124841301c405281750ad2031c09f41eba68616f41f892b6827f17fc30e921f0d46460a082c0a5041601c2066c811041101c600d8c71003601c414a831d04aa006c0668d7881db006c6b188eb188101c60668295063a05d405291ab0b9218341588105133e01c43ce801b1aca006c220864d1c1e2484494919303d65084620813f01d901c68d585c9079e519c0b8845d00e1041605281750562519c0b8836b2896041408d80ed0567006c6b242b1a3561724a339555079e05c433f95790449033640580cc855f006c61642a18036336c4348c0a852b006c14a80cc80e313c41d3807107e64b2c15d42959046342a066c1750fbe029406684691052006c2208295277a41449b2815501960c7410791b70602227c43f888b11ae1e747fe870b0fda0a841f28d83242a30f2150c01b1aa64854613424f8bea14da066c01b02ea1f7c0528223105222bc15b80cd0426376c49989232ae9033600d8cef19c6033467442238036203c685420f803633820bac0a502ea083c9f3863d10322034410820b18a2317c644883d0369083e00d8c7102eb02940ba93e70c7a20644068d0f063a35fc0da8ce484174ccc4108361230e02c4105801902de275a105d1890abd0826828816908ca4d943ec85ff0c3a07049e8923d2896027c2f29437136a15d20bac01b02ea08246bb8817003602948fa80a3289e04b408d9471063a11a4107833f044602cc2be84b9049e082c12ac1b519c1082e00d8c41041633ba127d467079e55e2111c01b0872182c95b953101be15847ff80f121e9083e00d944f025a47d418e8225042606d48d48ce08413006c05289451aed05d600d8d77103607fa052c0a5104205d20eac0ed176d05d610480fc827f046c1ad8c3703a903f600d8bc6814b08240528469027e1f7c1a98175027603f4406921f242a2c8c05195a3067e083c5c18b7f16ba06d43718b73079e04740dc85510e0a00f41b183ea841f203490a820f17ca2db40da8869173604745de420f901a485420f8bcd036a524c499893b107224344ab824f023a2d7a07ec01b027611a420f939b16fa2f7418e921528962dac19f80a305121b8ca7980fd06be3894150417584122ddc052831d027e08240ba880d164611a420f820f121a0c041d68223067e037448d80df1d5e3ffc3af82a116c9093e1278255177a21a45b64255a9260394499895716c5093e5b888691781088e1b09189234e2e6c5c980e5173d083e44f88a12326248c7078bd529262f420bac01b08d2107c3ef835327362f3c5be8bdd0f0217cc18e88290ca246dc5cc817516d60cfc15086e31d6a516c754417580361ed422f918902ea2eec33f93ed0b92093a08ec13b243e0f3c08e420983fa02920f1c64d17a905ae8d3857c814b05ac41080a482d7029441181fe82bf006c0678c70823b05ac3e881b2814b02944128c55014a209408e80a5027e107c5d5880d175e184c12a959b174504760528825014a04fc406811d067e20f4067820e823b34348c492150c2a0d4c68887df01ca390c8f189f682171b8c3708c0e814b006c09f80a517522df45ee88af101e2f3c5f080cd9c1e184c5ed40a5803604fc30a820918b632044e788af101e0f8463b8c851c1e1144490892910ae464c0f58ddb1bd65114627879d0f461e7c3868453107e0abc18a899917de46a44c28c6b014a057c06681e2814b1b8c20f80a50ad20acc15883ed0446057408e810a8413006c10488af1a15082600d80cf0c2a04fc20f820903fe203c1f082cb1c1e248442b919308920c946778e4319d50c96229883f062a0c92165c01b0596361a192c01b089a06f43e98921125a215c8c9887f03c605541a0889b051230f47218c408413006c09f80cf0c2a107c0ff880f23120824707892110ae11244cc8cef19d6566c66d42098036360c6c3959b1aa504fe1048821027d0c0e00d8d76827f04fc10cc01b2afd08261048c75027e0824192831d06060d3430981fd17c61c443fd81b5126e2e7444083cf234e0d845b785c304310d3609f8209060620346bf4303803607f45ef420984122064129c01b18e1082640c801b027e08240fe8bdd063a06d45cc942b23ea513c5e7812d235208942be8b6b29b22eea104c01b027e07f44038be0827f094c4118253104a006c129830323120824309881b1b1a2f7c6418c3f019e04fa181c253104a006c12982090c26206c6b08d8d17be320c38883210a9e114406787fd23d233b44cc93248597006c6c1813f1861094e104825304aa0b2c40e8d0e8597006c104825304aa205c6904255a31220f419f87f301ba037c29c8a411ffd094e12988171a1d094e10482531032343a129c01b0c261f545d48d2119fe316c68f81bd08a250aca2782530642153c689811b126624e49f885690be2231c44b86db0a0e1602129c01b288e347a10dcd7d0aa634ca107c0dd01be))) (q (q (ReplayFast.packedGroup 6 0x472072c071101a021440c805901ee04648c4812503ae1044a2585ff0276058c3bd87cb036606e4034857d0ade0fe40e085930a46183406c81551a1e331c3d28ddb041224d42dd80e481b3344406c8ce7075e07f40764163a5ea165c2e9852b0c59049603880f72312016408c8819010a20340928163036a04720b1c071101a021440c805901ee04648c481251a1e331c6ed89ed12650496688890301b2339c0928329040904961d781fd03c503de1f180f6823b07f45ca40f780e22064042880d0b360474092895104aa26540b180f70826080410f811b036a338c5d881fd0aa62d7c0ea8175172d087e127921e840306d40fe8b9c836b07f42e081b481ef1c1410080f71242464c6ed8c7f19c6295c509913884031c1467a821f1a06080468b42558276512c127d45704ad058e0388125023a2064406824f04aa0164044816284af487c0d9814b031d095602c81b9026e058e0b58162849f33dc6948d191a4e306c6828553083e05d624680ab0cc104960388059010a166c1ba812482d718744b6416383fa2f32092ca51011e1b2409b812d036e04940c783b71005049603a8077144d047603883610106047207bc0f713ed04760388361036e01bc02c832d092903de70795371a2903660fe8be6810b01c4042811d06ea0492042c07100b2166c042957123120f3c9f385ff038251f48d3816b004e487c7a884ff07e6093a042c071010a265407b8819079e016422d93e7101a17fc2cd8247234e0d84915870507ea058c18a817504aa4adc06c82fd07e60a6c1d284a306de1efc3e2867c84ab157c30983130e16095420984450ff624cc49d8923107211b45d881fd05c6154c84a91e906b629a40ea8bbe84ab0954687841f174a1ba42f985f519f505d6136826f2bb62ec20b1c5ff07ea091c22d8d990616563c95b92c9125e0fcc90f823b29c2379a042c071079e016404281631ea20fcc0ba416380e217fc02c83cf010a0fd49f3859b28ae4b240b14255843e09547078921232651145d58a691745087e6928c190dca340a042c361230e245c0588019010903de038805901ee047490a81d707e605d4092c55f063e174c43d40f7879e01c49f385ff00b2166c0e0812501ee487c7a88137025a0fcca5f8027043e13fc127c45b048e379c1d28aad0f8a50dc14188c12999087e03880f71ea20fcc90f812510320f3c02c845b27ce20342cd82471bce05d41d28aad1e9226543e2828328f6576c11083151a86307ca698d2a82eb0f3c22d824711fe023c6f383a509360a8a07bc3cf00b203dc0b5d47d02d503de038812510324f9c40685ff00b20fd4a2b92c908b6091c6cc8313062a1c2c6bf841f179a07f407b4163879e116c123808f0d920c4c9b48a26824b46a41b040f79a4e4fb468240ed92062e7c5b8832301ed01c600d8071195d033600d841f181630c462087810be60822038c0591376006c09281ff00e2107c02c8163019a046410f80ed17322dac1d78323114a202c5f040cd803605d40fe880b049e033466d8d63184e0c8c0da40cd8036107c2fa80cd181631041048781090e30c2127c01b17322dac5dd891317c105d600d841f1292202c0fe8be117322eec2fa8209242a558a0b1c01b0fbe016416d882902ea0464967824f03fa26445ee85c117322dac1a183af06021b8c32680f7113e228c1ac8bcf0ef61dfc3be888b106e0a3409d85971f0a3a8425085d30ada2ecc239855324b61d14479879d0d02235c1c9863302c647ba127d18902eb006c02c81751292093c6a480cd80365524066424f80361f7c992841f187a302c6138329075e10fc5f841758036107c96781fd17ba2e645dd8329049d049602c82ad020903de20f846d0ca216fc1ab40cd86461b9c05583eb285901c600d8d7703fe01c402c80cd01ee0af440b801b03fa17040da8b9881ef006c06681ff00e201644a4881701da2f745cc8329036903b60fe81fe819b006c02c84832b0101c6181880704250166038805928a6311402c8825019a0164a29807101da184c092882104164ccc41e854302ea03dc4cf8cb10c26390c51089330dc60a7207bc44f0fbe03dc9f88c0310d2329a0bac44f17ea326c37193f0824b0164a298071024a05860fe8b88824b514c64940ed80b22034a2980711969033602c945300e220646594059803601c402c847107b60c449c191b3190631ac2e485e7019a2df48d58ab9180a50f46278c5b17de32143d2928b08321b9c30995970ff1033600d8ed318ee15a430a81fd18b6203c64280cd189e05843d288cf1bb5039641a85a0819b46cc2e783db027210c40e0834526fa25343c28a1507fd016603880cd01da016455c80a480b3006c4078191024a206c9c194430146208c0ba805904ae03943888bbb17d2336a12bc01b17ba338c067885c80b3006ca628be119de363c6b180cf0892216442d88bd1246212c440883700b105d600d8bdf19da36446c680cf2a71049600d8c8f171632fc06787fd0e22208c65d40ed819a041409283db2706510c60291b30b92179ca1e817503fe03b43bd94911c5903b620c831d01da0a84104d4af0fc905d600d83111aed049603880a480b30c842a786e11d72041c28a874907ce016417540cd80e20f3c092842b1036203c229883f056e208c0668139068a4df450a82572a49033600d88af171632fc65b8cbd1976) (ReplayFast.packedGroup 6 0x6f40c681d127e60874317891f104e151c1418de310090746311846526ca1f640e1842f045a1dec625878b0f921efc48f923d104e15d413f8805013e1b6c2f283150e16179c3a291970fc106f604788ff15be0bd448f41af80362d5a0c6c01b2a0d05d600d8b54825f006c116938f023603942d58239038604944a3842f07ae06ac309812f062a0cb419c844b10521e443b193f32baa4d5c93f953101be158410787fb191a1e9449b858b094e20dc0c6890f05ae1b6c38386bf02ea006c3a287751a7106361eb818d0a8e1b320c6d5d506fe24040f3412f823603942d5823903860494217822d07ae04bc3c881f513861d8c45a95d526ae537c93f81e70e0e1a2435f8e84825f039408d81ab045a4e3c2d58239024a251c1eb8829146e1b1443093ef025e0b0401391cb231602d436d921d0e9a23b4392820f0f9e1dec0c641ab80362d641038d22831b006c3d28ddb1266248c0c68d611b0a4f8469d418d8ba21f8208dc823116e482422c95e70cea0cdc0728167091e0c840d58711031a037408d81af131e3ffa08dc01b01ca19d445b8167241211640d5871110360c841ee8337050a54843558bb10372154c08d87150e8e2bac5ef89090bee15ea0d7c6a1243601d4a00418d8cea22dc4118337011e063406e82cc8357006c5f081f116b1063641180e50cea123c0478bb10aa6020c45b816706420cdc963818d003649147fb418d811e158a0b3c01b2af90496217812507f61e641eb822d2baa0ff407285ab28ca19bc0b387911051059e19c8a25282e472a092c0e52412518c2d540e580e201641eb89dd027226dc1a39443122e02c411289df010606ba06cc01b1ae9028600d8b3a804301c406c8c11018e075403180d900422e92031c059136e51940b99463004655541f880e51ea100860638059136e075430c8879143603640928c931a1e331c1a18161101a208430c88790c123f442a18d110c2e11443e9841b037a55c428281c11a0e280c6788d0d0be61e0470783270dc624849ff80212326225434086af0e1a37ac145879d0f420f8c03187590b8e02842b384ff1181058609d93e50ad6075ca2594f902ce0fcc05981610356513428887c300da16ca063c059136e06340ea86190bfe3f4406381d106a9031e02c89b703aa17fc7e880711042063406c85430abe324c6878d0719f230443c080ab27b217140638a5083ab006c06c8d0a831b0364092c81903fd036602c89b7024a17fc03880d928ca05cca3180232aaa0fc47a892b701cb167c2be40d980e201644db81250c3217fc40c88211fa220340c68879143603640fe85c103fa240c0728481171103662b580d8831b01c402c89b7024a18642ff8819031a20847e88543101a157c0e881fd17122d942e08bcb179a11145e48bb503aa0a5c8d841d597922f0c5da864d1d96534c1d683af0d5608845ca808f042107460388059136e07049f281d7289638bc24f83f924c219da0dac66f043104960388059136e0864011811d097651b40da8125060506d60388059136e06d4a328218836b513c09691f500b226dc1b2869a82f3006c65f8d911c1e361a0bad4cf15ae357a0b3d57103624d2c05989de82c3181409d856b28962b4437d8759036605dc2be41378a564eea095cc250256457426c913682571374ae6411d80364b3203cc01b1a5901c602c89b700e20f843ac88b700f1046600d8c8317be36346c889bd1ac103de21a82c1044a0b3a03cc9af1bfa0bc401380dd13c901c602c89b72312245c03885ff1fa20d8400b801910420462038c059136e01e448b843500e21ecc5078829090a25d4058811c80e30f8c02c89b700f203dc0388917086a1d6405080b10cfe074c50c81a710520cc44ba875d1e5902864ef802711e216cc0db84bd098501c60958a1d289e47d42d982b5025a0894050807081ef01644db8079025625241488917086a201c30f8463263a177c51f85b1285e277c07b89e48257245c21a87bb02f2059c50c80b1057501e61f18078824b006c095407980b226dc03c87b3141e04941058829090a518c1fe94652aaa10d4abd822506720b52095cc71195e35948db8ce0824b245c06e89e5023b0f8c02c89b713be1d6440f81b6823327a42af407980b226dc4f180dd00b226dc48b89e513be16cc50c82b5086a460c03c806d122e01644db89e5069503de148843500b226dc0e0846310164c7494f92c9245e1c7c6eb8305025608c42cc86ff0c12142a076c01b26f502860bb80730b6501e609b812d014101c63058437003212f403c806d01da19ec03886f881db182c21b88170fae10d40e091bd140a0d443e587c905f60a12038c7870fd63b6c147405980b201c4042843123d50216038813900b20f6c0769443270646cc2e4808508c2221c8ce408581da01c4a299443270603dc04283db00b204e42188501037220a48d1833481ef0f6c1a4943281db021403883db00b2514c09c81c127ee510c8d994b1016217242e685cf01da074441440ed8522118c25a91b9077a496c16283a2810b0c44038c071104a021407680590232058464940ed80e2208404280ed00e201640fe8b8902d6254409b8a5081db324c042c071104a01c4410808481cb07f45e540d98bfe04ec15c944a810b0214038880d0bfe016440c80f702324624092813b2896058c3bd87cb0366055406c80e507aa)) (q (ReplayFast.packedGroup 6 0x3f20d1c333104a094a0bfc63529c904ce0d19064821f2bd43718b34820729a45b186e3177d035e53b8bbc81932bf45ad8b32814b101c016837880370ec41a187810fd10056407863d014a115c00a8621003637f424982fb07de144ca3682c903ea0b043a9918f0519029621580150926040c95b85cf0036115c31085bd2966144ca368dfd0c7a070405282db0226204c93e82f10e0a03ec2b0832527a2536c06b90c3063e3f4c0e9817b0122043c064827704da09e4264916d2266447484a9167006a1a1c1cf4113840207cc43481f481f70c8418c824e814b03ec00a863d0926144c08181130bb2029400d8dfd05f6084c40982f10e0a15841929047033e3db207dc0150c7a124c28981030226176405280fb003637f417d84570c4252cca36847d0266032c40982c9051a1d4c0fa40cb85e21c140bd401b802a040c31e801b0196029408985d8819700546fe849305f6144c31e80cb0d2611d419e82f10e0a30ac23e817b8ac20c9401280f51fa5044e069825281f7005431083ef0c7a0aca065c01508ae18842de817d2966124c31e842b1402074c0658f2d14661d742b040cb803618f41978252814b00fc01e95fa804b3ccc07d8f6c80370b6c00a81030196115c31085bd07de144c2498dfd0c7a10ac0e094db247a4f4416a8303013a074c15d899323fa173c06c836708ee0cec43482ae802b18f44db80590416044c22b8025136e016400a801b23e248f430681550c7a02941074113936e016400a801b23e2009422b863d247a188c109401b8d2626dc02c863d0416115c01285bd0b9247ec4ec90510c7a11d419e80df00363022052c7a512ba376c49a883523860acc76980a4804b0ccc3494015904618f406c863d004a4624157863d02264144109832702264d4422b85bd002a414431e801b0c1a032c1768252802b044c9a884570b7a17248fd809712ee011421583b7002a0bcc1e4402582264d4422b85bd0b9247ec04b8977008a10ac95b8025076e0a4400a40258c7a115c2de842b26a2172495b91fb2aaa0092089c9b700b2115c31e842b038205ec0bf8985022653249b285c90bae47ec9a98045044a130404c8ee3081e0e6c8fe8397073a11dc1988279294e1f8c19e84c901be006c56c829b12ca1aa4270881b05e245ec812917f21a2449c9a29142866310ac22b89b700b205fc0e081132992175c2e491fb26a601142608099081e0e5c23b817b044a261419e8ad902f605fc4c2863d136e0164089842b299217248fd82250bae4d4c02284c10132070422b840f072e11dc19e833110360bc2198c42b08ae26dc02c817f0382044ca6485d70b9247ec9a9804509820264207839702f6261431e8823136e016417d8331034a448a198c5611e7203c47b641139046266431e817b02fe26144af81130e0a0bc4192915e822705fc0bd89850c7a208c2b0401588ae10ac0e08331299216f40898015081e173c9a9433188ae10ac2e485d7151e4d4a012c0bd0162115c05b8af9136e016417d842b03820894a5985c90bae188c9a98561064a0cc419a847506720a4406a80251286266a19cc45715f2037c00d897b21ea03fc7b74335a3c2037c00d911e8663115c57c83ad034a478406f801b12f63dba192cad701b1050e3ec83450322054c4008143086241449b284c1013a3b8a18fc2f10e0a43ca18ec741060e1cec3a1917e861713b402184aa80030e243b584b70f52000448c886b257d0c1631e81e28037006ca98430180362ff217dc01b11990bc600d932485d7006c5f742e38036363216ac01b1a910b3600d8c8e8597006c67642c9803633ba163c01b179d0b1600d8d128583006c6c342bd803634da15cc01b17750ade00d8d208563006c67f42ad8036347a151c01b18010a7600d8a9e852b006c64c428d803632fa145c01b15490a1600d8c0a84fb006c61f427380362daa12bc01b184d095600d8c14849f006c61e4239803630c2117c01b15f5088600d8b30843f006c5a242198036316a105c01b158d081600d8d3a8403006c6b141f5803636420f9c01b1881075600d8d3c8307006c63240c180363072023c067258901060239545065a03040fa83f3048e116c02081d505a609cc3e283a480830cb4123867903e61c4caa280c1008e0cb40fa8429086a0fcc968820103061584117804083e7011caa2832d018207d421a84290e260814117820b03e63ee4877420b87e608040a981830083010406986b680830fcc1238041079a0a12020c08704e2091c7dd845b0082493a100d55b28f6023c5d841f3803608140239545065a03040fa82c9086a10a41f984c924720804466955b0aa614240f9420189920802102c32d0d150806101820081830cb4023954508b636d438c80c117fd08065968549165503063799558808f011c5bd83cd065a1c4c964806f15421f1435a40478e260cb41238047058e09f4056c0972a5d011e3898097065a0a4410080ad05a2011c06040ad8db61bcc02a80ac84030cb4aa28713048e0a4404b88e72a76243ca978631045e293c45841f58522555c8e941e38bfe46cc01041d78e6241f20eac669116107463ed87dd051d06f61f89384831b006c072811b2b0607fa0bac01b18b6081c582412f80362c5c1038cca824b046c07285ab024a10bc11683d704724e3c097936520a211943118807101605bc0b48175035e) (q (ReplayFast.packedGroup 6 0x129a1ced15322c60d3489e439b8bf25502032c6190672019418c439783fa07c458f437f974a081c572437d840e2e9a1bccc592251018e26d806286eb124403143718a92018a1b7c55300c50db626c806286d7135c031436989aa018a1b3c4d300c50d8e268806286af133c0314355899a018a1a6c4cb00c50d262598062868f12c4031434189ba018a198c6ad00c50806100914c863b005407e42e387ae0b8a188c46900410c2e1f188fe860f06446ef405d80ba0d5a165cc530a750b1e32384a2822b169c08a40a587f20292158c66d0615088e40c808a836b07442a041ab8bfe487c01f91ae83534cfc9d0812a824719b4606405f901a203c0d58223036a187c3d9856b0b5a294c441805f1166048c3e594e70599048e09181b51106088c52381a90c3e1ecc2b585ad14a6017c45981c310160364158920d15ae158488d42b18ad616b434f8a530562143c2c686d48563293445941b5844606d4405846500be203ca31936520a20ac416582c7059b083417d42cb901e0d22163c17d115a1c248c4857d030246449a5803f00963cb42b195210f9a0a020dac80f03572acc0da822283530b1c0d54139a3120bea091c80d101e048c1a48e950c1207fc0fe820d05f606a407e4123901a203c30f834902722acc232812303fd0a863ca866a84af49c42b58aa284ab462419f424f964a07c45d54239974607c458e422f89f21ac45fb421f8f5a2832100d07d0b3a45d20d7c5fb05a6583c29e411994962c92089c067015a155ca534105841a0cca081cf53034a42b206bc4f502ea155c358407f80fe018a067c10301ad021608288230109032e15082ca810b0214045870505e2510c065810507a6044c36381a305b64f4c07e80cf203d044e042810507a6032c09c8e950bce10c404583fb08b211541be877b035e036417880fd02321f8412989210226464ca2341af9046041604281050197022c02c84fb28865194011836a810b0d8404280c50116208c04780ca810b229c1ed822f011608e4397806301560314adf81af010a088410f8549091a15747e14085a9860804042824f069a0d9a0d7d5bf045e02ac062808b04aa018c110821f035e152424686e71f861d847e342558116208c11cc0630156031438282f10aca0b347e9422f80c602ac0628af7045e095c11c82070a9209541e994c32b7e3f0c3b385648473095c246823885ff0c741838363060e1cdc39e9106857b093455a429d81be0d02145c069293e49ac0c341978372269c17d41338a1a065c099426f833e3de211ad08103323de20cec6c1050d04ae09584f900c5065e0cb819d1e8108160169239275e146c92141218322048205fd19d0b7a0fa405f864f130d02fe8f8896f017d07564b7928283570a2c1d7829c82eb13dc1a38062825f01dc9b44125abb6018a045c08b10364a9a04ed4b514b1022e21987d702ea022c1e0845d1dc6519c0b8809d296a0bfc06d408b82ea022c09281a32985049618883608117022c3ef83670e5e26dc18882db0642206c097880703561c443d28613024a25cc18887df06ce201c0d583db0f2204bc22387c505b64fcc9fe83210866023c1d5806306aa154c198860327e10496092833e82eb0c440fa408b862207d43ef831107b6075480d84331bfa518c0b9946528da18840ba83fb07fa536c097836706421cbc936879123ee0decabd802714ea025c10282351176022c13787ce840b1cbc376829b0dde158413680ab04ea25020eac2db004616ac1e98084830712340314167813e2782042c1a3257a059a03cc2db02bd018e0318cf1010a2aec03c820316550306a9d954c810b206c41181831762209403c8b2b1bfa021466980d901820af421089212326376c40781d48183046c0604183904a0812042ca1b104a046c060807916560af440d8823101e081406c81d5084224848c994930306068c9bf83f32ab62ec203cc079002a2ec203cccf100c70db45d88079010a46d449f83390abe018c1b44085a36a11a44a3808506d10db6410807886d3081c59542ab815233e2114c4a92bfe129a040c2290556218c47d808083db17fc90f9183294e019c0f642b1a0a201bc9b2421f843e081c162415f82be03f2110c2b1040e08821b3c0d906cb205c18140ab815202ac12b427384e6005457b42ff88060bfa1a4c1530cde16aa1a3d5ad068e0d247b4429986120a641864363a2061ccc882436183fe0d6610380a0835301640d48946815702ac053822085e70bcc4b343578d1a4c52090c1210afe2c32179c6b9009a57a208fccb1023e0bca1aad0f911ea439a1a8d4a7271100063488000869f41bc889819d1ed10b362a485531a950b1e1d983b50599048e1068153058e0bea00dc5f30246006a1a6c0ab0dce21f44a7434b8d92126427a434989a23dd21a3c4dd18f90d0619d829703f20cca19dd1250336420219cc5cb27150cd61f8946e866714e42a28c608663504c25388e50c0d0cbe2e69346863328647e842f39962048c5a342ed879a0dba171c16b100602245f5414f8ad615cc0a742ad85da0ab440d82e285db209440c8d2485ab456c39f9158859342cc89d82e920150b1ea5985268583045c2f242b98dc23082159c209072a1dec0aa834e851b17dc6ed820912661dec42a882b06fd093e10f81f1058d08be13981f1045d080615c81f1044107d605081d383e2) (ReplayFast.packedGroup 6 0xcf408d881b085600940bb870505e2159480a8f6d27a6069cafd402582f60cdc19e881b004a028c902957126e202cc0969401004d028e38282f10aca41ea012c1a3067a05ec127881b03ce005419b8079063a11d418a811b03c205e408380a3240a032c38282f10aca009488e8261070e430a0bcc3370362068c19e881b115e036442388492326248c721880f02f101068c4804082f705ec105411b904a005408d824f159d046e412811b02f707dc18e411b8236209403e82530415046e412807d1036005414a8299104602ae055811b03760c941788705063e11d40bd807908464052055c0ab0ac10a6607e82fa852b10ac157829926e20054518829502ee486403b882500fa082c1a5807e852b20941e8829504150abe14c83df104a265c1054299a40a02cc21588d900fa105214ac0e9034a401a129c24f078e4b8203cc079034505de902937111b202cc08691fd004e05dc1274239865a53aa111c1e30239079e50d808f180d05c611c83a682a744f48a9835522e5050e1c68db8826320f40c64071a8a601c2053c19b1ebd027604e8a47028604c412780a1040e07fc40d811b10460c0c06c8253014e0aba0a1c1430142054c101828882a70d840a1c3eb0415027622e8403013a05c40a981431052088c53c944f23ea51c40f389a30ca652aa0a1c153079a51b44db8171013a1fcc4a282dd041a050c16282950ea20ada0a9c171013a054a0b8c09d28da093c1b0409d88ba070c00a80a104060a248d583c728ce175c0b88345231a109c3c285330f3202720b8c403002a0284101828928ce0f1c0b893bd080a0b6c0d18298880b536caaa81510365100e41181ff06b20054010c36100424a9a1ffc05f10510fee2c393b087eb43543e3823c83d717fc20083f90c8a460a0bed2a1129502fe2ff861d03d502e62ff861d017215f428f8969021a05f447c80be87df146c02684671e5d0fb686a81a51ead0fae10683e7802a07fa0c3c8e72a76061a1f2cb2d040e33e21eec08902d50f5e89c916f06aa453a0fec36f06e2352a085c1fd02150f4e858913500ba40221e7c3f127c50f2e04f80970a7d0f267af910f06ae444a1e2d13d22a60d5c7bd43b58d220ed21d1d12f1ed60d5c8a342218442439a1c5c62b07150e5e1a0819485730ae46a686e5185d0e4e6068467021f18d4087801724510656824819520f90e3677d83411e110dfe7bb8367229d0df68b7914f06d23dda1b2cf77064f44e4031916e85731b8c15c43239eee44e41ab914e86430db489c41fb925e46f4a438a34821f18dc25085028193032457b86e5021d042e687810b182e1b8c0fd8d4a805700ac8df4299878a114c12387e305321f144c18652863730ec46289888513209410540a7814e0a22182c51b08cd0b7616e8acc85d70e345158ab485bb203410542bd865a0af2144c289063616e2163c2fb23121e0a15ec3cd0e260b1c12386532a66260c35f86f084433d5c1ab90e0831b43e4870835521cd031e1f892ea81571574042c55b031a156441181ff010a02ac06282bd06ca1d743b38fb50442081c3738af6810b156c41181ff031a156c2ac8823059a0214063418d9046156c0c680e5254d06362ad81530ab6063215ec5590ab60b740dd82fb03ee0c7415e42df8ade165216ec55b104606ec0a942bd88de0bea126c2bd049a0c9c54242b38c325792079c2a301e60ab663391648547408c7f2859d201d0a36805900f06aa4072142cfd704e73f141aa8fca837709cc0dd80d9064e09f608d82ae84e7208c0ddc0ed0375093e02c89b68433093c0fe83ca83bb026c1e441cf809214ac48741bb8b560086072802103634e0c042411d86fa0e8a08cc39706fd03fe8ba8355227d03b6066882101d903ee07f80f91e61033606680fb01da0c5441e8305023a251c4068118823b18740e1946302e65194a6d955507e20ff4200811d07ae059c0a881b108fe4a920b3c5f90ad64fd40b385e4823b518c20083fd28ca05cc30e957b291e06dc01383c1011e027c8e583a9062e071208cc0cd01f603b41828119019a03ec0dd83d701da4f9c18281f3039e0c8415687df01f204720e7c0cd01da0c1407d81f303760f5c41e822d27ce073c07c81dc839f206407641bb81da03ec0668305023203b440c93e701f60334165830503e606ec10c8c5d199a34946588d270686376c3e985f7084a184c3d282df126624d410488531062223416e839306be073a10cc0cd01f60c8462a41198652081c08c41f3964a0c84580411d907a08b40ee8321199a349408e8d2683bb312462f8c61023b109414640fb904a03b6066811d01f6046c076411d904603340c6811c81db03b406c8321043103ee06c80fb064e0baa066c323079e036419481ff101e0f3c19180d9065207fc08d8327062a530c15191eb07e6556c142834303ba09cc216922304fa10746fe89b703e603346ed8209056624cc1af8855039f03e40e74323879e008c411894700b207fc1918207031a2bda1e7c16b0112200c07c80ff07c6108c79843cb840e2bb21e4c51f0a050f0e1f182fa8783025c96489f101b50efe30c9242876b01841c8891c876700fc0868069034e03dc0a443b196d22b2207ec1f701f90ebe02182288753172c50c93dd037d0df60f8837c8473081c11c43a7847207f457143a3964207f457343a1a7aa3f121cfc0430736))))) (q (q (q (ReplayFast.packedGroup 6 0x24bc17681851d82066c72240578042175c2e7840d0bc217741c580850fb61f74460802f0d82460c0168407033a09fc04784eb010e015c95d80a52abe0dec3ca80a303a102963ee85cf0bba164428780a3849620f475140578042178420685dd0bae173c46082fb00fa00bc8c182bb008a0e2c042802d081610043eb87d905a202c428c950103d616d48fe9509006354440fb80a2805f00bc1f18021005e175c20685e10bba0e2c46080570fb61f74360802d0b9e1774047830b036e02942c887cf093a22ec01840a595561a9c2874057804200bc2eb840d0bc217741c58085118200b43ee87db080e209436080a5036e06e408680c100ee131c3e780c90542015c18540c98fb600b420584010fae0544ac2879b008a0b5c31a920b28c6563c3eb84790216033a060c1b9036e043407e8aab009a0dec0a840a58042175c20685e10bba0e2c047802f8042175c20080c1005e0324052803f01b249bc2de88250f05036601684070f2e0dea064c3d9018100be6dd80210bc210342ee85d711820bec06080f71c620d4c1c5840101c206640d2802f1c8a3b041b98f130cca1f34785822b246e23bc4c58e811c1a0e643e3926704be3c549a78ea3048a089a060c0210bc210342ee85d70b9e230417d838b010a00b420587d701b203dc71880c1029a4c2416b87d7019103de0cf8dba81b300842f0840d0bba175c46082fb07160214016840b0fb61f5c27580d9298203dc08d958502260b3c010820d0406048411f88251619048623a81211c61044e01087d70fb2178420685dd0bae23041c580852a020bec20584012a76044c01e8eab077a499c0fb82971e21046e01085d7081a17842ee838b09ca230417d8085005a102c20087d905ae0b44a9d811304ee0cb49338337053a52a4159818681ef1f5c38280c99e1e080c06440d980420bec2eb85cf005a102c20684010fae1774060814d2a3600fc984801f05ae19140fb8a95019e37c205ed23525d902de11280f080f7008430c92190345010601088210042461c01080410496091c05b807b01ee046c3de864715e2206421a80bd01b2096c36e411b804210d42ff81c10fb2186c160891081b3008403880bd05f60924112864b048e062412584350bfe029c12c82670f864c2c06c921d026a0b7a07bc0210c9601041238071016e062421a80f1017a0bec292930b04b2096c05340b7804201ec020824b103209241968779086a0a4402f87ad016e046c07b813323a608c437886d0826700843bc8041049201ec02f80b7023603dc1238071086a192c2ff852526160964a81802100e202f405382fa8237092c19686cf157e0b9c01687c7050d03de010861900e210d42ff81c10bca1e340a7822503b502de0108619049609241968779086a0a4432585ff0382096c4fa930b01ee15cc91085252b4a542203dc07b01e2008430c80410492091c03884350c9617fc11285732a0616c203dc021016e192c020824700e20624124832d0a4210d414881b123120bec099817b00f61b2408d41b1804202dc0208819049210d4134825b0f9e27d49858671016202f437f86470142561208dd1d5023505ee12886b1149902de0208249086a099412c826713ea4c2c28c921d00f7481c07e4041804210d42ff9183004217fc03d940500e21484020864b23123f4409682fa80f70084038852100820cb405b84350c9617fc0bd86c90aae0a0417d880d005a0aec05881b12c1e24942c284df00f628c4af6812c80f70084038864b0bfe070403d830d03124ed40e941b1804202dc038852100820cb43648281086a17fc15d802d101a0bec32581c1036206ec18693b5025a074e30c85e48377011c96441b1804201c417d89fd025b04b44a341a3829e16c20bdd18902ef05e42af4159841a056209cc02100e204e205bc32d016d04b610681f717222ebc4ae8b848197203401040b7804210d4148864b0bfe0aeca77830908c600840bb864b086a17fc15d94ef061a05ec8c4812501964c2c13880b681971d34a8040b7804210d42ff82bb016e02c40389189230605dc020812d024a1484065809105b21b2441081fa8197019c0438179128e4dac2af80ca82f701b49b44179904200820bbc021008204b403885ff0c32057c01f814f0b5e27ec7e8415f804210d4a03412d804201c421a864b0bfe1fd4a5441259032008208dc5b3069e251c639835706f1041e4a38189040224c432e949911de48dc27483788083008440c804081fb13d409240a7932e029a078d1870041036606c84c50249036690584f481970a8c07882ac818701b4059c069285102ae7ab836721cd022e006935480430084411808a814325f401e8519018502760b993f4811702ac105808b0166032c04e80a08197009441f409d816602740e940b38116206c045880f0426032c050808b01fa0c0c06c80b303e903f613e808a81b303642108921295a083a065c1bb011603640128015101e0f84363845501ba057c06f83011ffd02ce6fe84fa811707fc0558469011620a41ff87f305ba093c1ac408b8156082c045831106b102ae07e820d04060f9c05040a7814e3d2a051c0df01ba0a5c19d810d05163de203cc0df0e0a033c14b8f22804b209419e847501b20cdc0bd807906de009203cc1b1115e206c2158015011e20540bb80aa804b0cdc0bd81b1115e005403c81a305b6) (ReplayFast.packedGroup 6 0x2f6419f94d080430084041922f00f2067402e407987c6020c000838f011e022405381a7041e01d408582250ad60454032c2b111ca1f3a02ec0a70042037416d8083245e02241f1805f00020e3c0478191041601940d989b3044a4d04003856b038a0ac425583530f9e24bc9ee807904c2017410c82d50e721cd48ab4079843204741988079222e41cc93a90bc823b42ec8ac9115250241c203cc3310e62446485f927520e9017687690e921d61cc410c4021810600041c7808f0112029c0b99463127e519403283f10ad60f0410288e5020e05441f1948e8003023c0418089014e017400080bd1bfa27c40b9946328ca087c10583f10782036c0bc81070abe0f2c03c87b727ba1bc4010813080f302f4a32808913e2020c06d808f02e6082c02e81790abe0f2c36d946307e20f040838dfd00be04942008a1b14ea0c5c1f1948f0002150c3e780790ef609fc18a82cb023a071c1038b3f08322cf44e981d18e222c0a0e3cd070666071c68785f30fc1071e49488370e8a343208ec315023a341c1998d27165234a42f99294823b081c5a040bd847e0276018819c80f3029c3e782b506ee071202ad0c722e20ba480e4021814e09b413b948f013a05cc0a887bf0b65000697b8055000200c41348275011e1f2409980bd02e600841ba807922a502f63e285b280f306442bc9093208622440d3811c80ab09ec97b911280031f2400092f72255000603c82790db60154134827b04ea01740478083014e166c3e280bd044a071c97b8000838f166c88690ab222216943b583b520c501e636186bf04d209ec13a805d011e020c044807925ee443203cc1d1014e166c04287c5017a1e3401381c7044a15c4147829b12b2000684790af000244b202ec08f036224fc0d2807903ce03240f0805d02e300c40b841f1967a07c45e4417d8a9e0f9208ec84d20dd031652e87370e6645ba054d04320820d54824409986ba322a02ec08f0a0a016c03c81e106e2017413c82750152060c06283cf05a6518ca97809905a210a408e40c5811e078403c850500b6031428440a98a0a05f47e182d3015105f686f80ad01de402202ec08f0a0a016c041805d1166088a02ec08f0a0a016c03c81e100ba02b4284405d811e0dc4282805b048a42540be805d24ee088a02ec50522c214248609011018a017414f960a82fb44d48999131044649dc0be83d2848b023c1b8850500b6096c1368769061a0b8417f8c790306402486f80cd0ebd07fe05281ff0286003c505423180ea071c8e841f599f2153c68641ad8ad607d20a8c1a7035a029c01f89f103d20874aaa815080f3042c12280c90462091c09581a700f201d40bc8a9b035a06c405385af0256205426142478f8a06ec0d880a70b5a01dc0d880a70f8a38642d6424587c6523c0f0823f80620462118c04d248108a6889911b069a443a113d0e721de0d348704223844644bc8948363226d088e111914706aa4572111c34d06d64532010c223004102e605c8020844b0e2c01040bf817e0082109c3dd004108464d58020841f0ebc010420b87520082100d5ed004106fe0df802083ff0e6c01041fb873e00820fad367004107b61df802082cf059c01040d781ae00820d5c1ab004106be0d7802080cb019401041eba40200820f3d35f0041078e114802083c30bbc01041db85e600820e9c1ed004106ee18c802083630ce401041a5865e00820d1c2e30041067e43d802082c7058c010413f827e00820b5c16b004106760f180208333192c0104189918200820c3c96900410616a02802082f7242c010414f90f200820a5c6cb004104d6401802082671ae4010412dabee0082090d60f0041046e70480208227514c010410b9fa20082083cf51004103de9f3802081c34d0c01040d9a43e0082067d3330041032680980208183202401040a78c320082052c5f90041028e30e8020814318b401040858c56008203ec629004101ee2ff802080f317f401040758bf60082038d0e100c63d5a02bc0210c321f1412b4041804e2be40c095b0805f0eec010402d8c6a12aa012c0210bae173c2f0840d0bba23041c58085008200bc8c182bb008a009495b9457005a100493387d70fb201e441287d70e0a0cfc41e810b1d5900b6010840124ce178420685dd0bae23041c58085005a1f7420587db0fb2015c23a825f06161f1c1ec83cd05f601ec096405786120c3c49782a480830094017805707b2010202bc0210b9e00bc8c182bb008a02c40f585e1081a17742eb88c1071601c401280850062175c3e382fb008a0f641e6805704ee01d48fe921914a6062203ac7d901be041411a40578fae1f641e683d90f8e1f6c3ee86c101be0a7c022802d081610342eb85cf0bba0b4454d9309243a47f44d1875b24163c2c7888681020d00c64128020804b00bc2008031004a1b1a018c02108021f6c3ee85d70b9e178420685dd11820e2c01786c123060aec022802d00ae028c038832d01620bec9e88075010e028401885b523f900c6010807d0bae10342f085dd07161f6404288c100620bea03ac283014e043403a82248147008402b85d70b9e10342f085dd0716021420087db0fba230401786c1057600b495b833f28ae052c93380a30422078c17d8185014d028e010840124ce175c20685e10bba0e2c04288c10fba102c3ed87d9080e023c13082fb0626)) (q (ReplayFast.packedGroup 6 0x43ba00ac03102f201644a3805d002a43bc277855e802b05e402e801480b3030402c81a30159016601083e300b2018470082b1022609d484490ef206a4354295835b1bba3ec2030c059006204642cd8059004201843e48a3c80c303dc01887c90b2e341c3e280cb2202081c03040c189de43bc2778179002a01d406081db047d068e2a1819109da016a056c54302f207f4113805d09cd00860d38001811e05e4010855f00ba000405641638a3617941829438815b093c11f40218062076c08c800181461a94018817900420cfc41e800100ba251c0a780e100ce16f4200905101ee4cfca6d955501b608f411887c50f8e525c5789437022608ea010c17900020174051814f00ea038403385bd07fa0fc4352933f01b602d401081bd059e09d405089b3019a0632010c0a30d4a05e413b826104f2000402e824f029e01d42de90510386008436d86fd014249b499f8543247e14741428023015a1f3c35492790de102b60bc827704da0c5407b80a30f3a1efc10e80ad196227fc01880e582f23432056c031059605e40568207039a072c19991991a1d02b60968745120e464c3fb8b408003038405185bd07e2000403d80e5256d0086018817902c5000607080ad011e05e401880a30d4a16f40178001128e00840b1c33f04da0cd2010c02f07c606cc070806701461a942de80f7006205e40de883d02c6480c433823c800305e4000802082c705e4018883d0b36058c3e284e70479058e1f1803102f209fc91c8dd302960eac3e7414181461a92052c0750141000600084af014e02942b5932b0402069c3f7412d83562cf2089d5b9028202940898179114e1a3c09680cb00620f6c4ea938f0f2e46b4050826d045a3ac40b181e3034604620f1c0df107a40d47d88c6303922cf2096c3db235a09d49c74105825a4144352810483a7074c01f89012bea0382012c3f90049078603d922c811704ac0458174835b1f3c5fc930512c606a60708782833b037c17e813482fb0234545406580ca04ac0db807723a905c60d68201120203f200ac01503c20bea00ac17102fa153c10181a9002a2cf20b8c17d02e20bec2a781f7179105f60be803103e905f6234817d033a0b320becd4b08d205f20f0c1fd0a8607420b8c54303b605c42a781f083b7078412741d187c6023c3648a5102ea08bc0db413b86de2b2202dc1b10062074417d805b03f604ec05280c10231074601880750182042c0e3824f0231071e0188fbc838b083411b41a9841a343209bc10507620b72091c381155d043e101820d163d0426086804b004d03ae1068d0681d30bd409a40c983d216f423094da8093012402680d880e30cfc41e807080c736e478480631d9d01860d48b4a809f0184064804f06ce457a027c04f00c20dfc8a440c9809e01841bf8f6c80c3013c1be804f06464ea47bb80f51fb1015e1f78122809f013c24583650d320e0c80f80e91eed013e030916f01d6015c030804f1e1a4e84919800d1e5e07b428d80c881d701848a08699274e41ac9d0859b24ee42d402b8075009e3c3407585a322f60ed43b587c9228903ae053821f09fa1b0c147405780c2013c02b8f0d0212450434c8383201a03ac190913281d7157c3b280eb21c504264b580a70212078c007800d2452090431a84a50b06076a027cf191db219b4027405780c23d9c7bf866d274248cc0068057095501867bb8061038904261c9882e80c30d048af806112d61bac295901f01c63f62030c34122be3c3c78680a700c202942b585e50a36043c254800f001a0902030c96124ee432409b8fd9014e166c7878f0d00ea146c2f285a30b4a45ec83f839100c221c4428810901c6412c80f804d005b00b41c141c58d560c9a07fc0ff22a904462b58110815702ac87741bfa1f20dac87041bb82da06ec0df8369203a0b948b841bf9e6e0b947bc41bba2a20b948074079a2a201e489d41ab83a22d020d4cb430f4a2c520cbc9fb294e00440d5402f82f200ba0b6d0f91eae0da487341519efa45d41b49154829720f419f818c8047008c889407180e243e20a1d06f20d20d5483e4131a50a0834592408384060834580402f8abe020c0928a9b0986049438281fd010606c451c803104461f143e687c904ea00bc114839d04f242544db835d044e0ab423589010c92324a041c1251536020c0cb93d70abe04ac03287c5097e4e9c0dd40838f9a157c0ba812b010656aa08ec26f2099022e08e808b2465047608a896b000e15ac05380a50286179408784a9181a00340ff4115a4b2129402d84a70c6a13cc0ba4065874601947b2834d1ed1020e064896b035101e61ab8f7880cb0e8c1b3836d2251017600084af014e01d40a780210ad62b44100814b000e0172010c031033a0082011c079224100860328001095e50a40d9803f004216cc3e287bf037e176c1058007014e071408c802328c651940a883fd2af60f0413691cb026101960328173023101e61aa910e80cb05b403481a703c203642be855e80430f8c021805b275e239403a810b0a36001c018802100ba06cc03a80a700ca06740e24065814e044c10e811880bb029c4ef85a7046100860218064800305e40188001011e020c1c7807905620f8c010805c80f303242b5855f0a36062202ec001011e286c0418089014e016c25593af00ea18d408581370a36001c3c68027140e) (ReplayFast.packedGroup 6 0xf8c1ef8013001a1bac0bc80cb1e924cfc99a807101c204dc11a82c6801b003c1ef83e3001a1bac00b8f49000e01f400f81a8802f05dc0064013801e0f7c1e683e30f9a1bac7a4933f097e4cd431a863f0472251c0bc812501c21c047f4804f1f7a08d40ac81d6801b0f8c3e680130256003c017800d266a1bac00b853502f204eca86401782f22b2409d8a5c801b1f34009812b005e00e4339800f1e9212fc99a922b0c7e00640069413136e05e409287cb002e0cac1ec8148802f01d40c287cd25ea29ec2b3821b002e0e5c0ad83cd1ef21cdc671403982f2003c00987cd0072028c7a49335006208d40628fe880730294017c7cd0116004e99f800f814e0f8c0078013007209dc47b827100da06c4a5381eb25f6078417d94a7012205e401781fd06a207bc1018af68073003c3e6808b001e016200bc1951ee9004e0d2800f87b20f8c1ef81790abe1f1c3e58007002600ec0a68039001e005c2ed84ff0a3a147c15a8077007e1e0c12e8040807f09dc1a889fa802f1f341ef83e30f8e001c1ec81790abe1f2c009803b0072003c0a680a7002e1b6c297803f04ee27ec1fb82250b4a03243c1403f824a05e42a1805f014e018c3c182250b4a26942de86a515920b7421e82eb026e2b2c52f89d2802f0f7c1f187c7000e0f640bc855f0f96004c01d8039001e01d4053853f017602d43c18181002d003e0bc855f014e14a4295851b024206bc19a832d001e52cc3c1400f814e48a431a84ab001e48f43c1403980760f8c1ec81790abe1f1c3e580070026049403a83cd07be029c3e6803f007201dc2d288b3245218d402e80510a3612ac2f281c3210d01461ec83e302f2157c3e387cb000e004c0a683df014e1f34031878300e208944f8851f00a209ac02a405d807201dc45987cd07be0f8c09283d902f2157c3e387cb000e004c01d803f04ee015663181311591014e1018b2080731f341ef83e3024a0f640bc855f0f8e1f2c0038013007600fc0a680a700721d6a01fc1790d6605fc26183830f0604d4038403982f2157c1f1803911ee0aa4a0f4039934a00e4027403b87c60f640bc855f0f8e1f2c003801307be1c2401d800d00da01dc03989a3156e26947de403b800e05e42af80a707c6007c8c483d90f8e1f2c00981250f9a48a40bf80370eb615cc2be941e806f065c0bc855f23120494914817f009e029c45981c100ea14142d282250a3e076406c804b006e00e65648acb0dc62a1a01bc07f1e9e3dd47bc80811e61004e03a80a70ad605ec529823100261d5201ac0a3038608840b68057015500ce0468087004d008e010812a803f0704295810701b210c400ec30505ed005e07086a500e60f2c06d40119ef21cc47ba400b9e1636ec1b48ee880133c2477383691b710016194805c8007001400181790012002c144824d05f60bac15e82c68017000c07b80ef01f2004414680970509002600280fd000605e400480010016226400f801181fa03bc8ca828c8017000c07e8179000a0334004c289049a07541758141058d001600280fd032202b401180a90326050c03480910022163c05683cd0045001607e800300424bec03380ef0519000e111818d01fa00c44a382770046001413680fd00424bec035890104ee008c004800b00064ba420483552171002e837835520d1000e436923701fa09dc01189010012008497d8067051a01ac00b803f02f2002c139872d07ae00741aa90b3212200cc00181df02c900ce07e802111c60a7c2d481d303363ef200ec65701fa008497d803f22523b9c849803b09d24e8c115829f02a60d4cab292611346161c0c4400b90da48dc455887301fa008497d8067051a01ac0298095006644a485c90930cb600d410b822b00160d4c0ab89a3003a0bea019c09510de2114436923706aa42cc84882170cba00cc416928702ba0a7c06882db0295002607e802125f6019c146806b00a6425c8a6913720fa431c10a8667007623a44368873115648dc274822b053e0d4c4d18577092e141417d956502ae0a1404a800a800b047c018894701fa06340bc80092092453489b8349068e00dc84b835b1066217c43188650e52210c4278261218e00e495f88e9262603fc83e838500d207541278089000a3f5c02a81690231015616d8027031e025c9b292ab00a900e68a68e13218d00de13680fc8013047c01880fd031a088c08580372252024c849918506b6217c4318865246e1ca4421884f112623bc060906f00d2068485c8687000a09cca53824f1d560f5c111808500fa3b9c1dc894b070a0e248a880ff0d3a1efc3ff89790f7a19f432381b4800b00e40bc81c90252049c0c180050012090c08080ae8343063413080fc81831ca407e92e904c242e2049c0fd04da063201bc355021600c44a380fd031a05e41368261212203048599185006e0e141c4838710be218c07f90690e52210c70982db03aa022404982c90ffe4aaa049c0fd044607540c6817900620cfc14f8069260612e42af92cb0126141414283a1015d047e07e818d04ee044e0568022821741041aa904281830d543428349212242cc3959312815b0684054405d823e2b2202cc0750215005604780590a8600540c8805b037d0166047805921de00540bc805d267e063429589b30086093c01090351f6200c40bc81c902322cf40b58c6300c3032c06f405982ee))) (q (q (ReplayFast.packedGroup 6 0x5401780010322070c005801704f2003c00187cf02ee021428d85832391005e00881790062023c00380ed002a00840178947000205a40aa80f7013a06440058125042602241368279067e003c00189f302ee26cc01f82d70f721dcc0658411290e005c1998b1f1a22343c6638c930bee0d0c104839506be0d748164017840e2d0458983d5161d00260088179000a00bc00080f7013a070c00580310372005c0a781d10d92032c0128aab01fa1f3c0268af126d605ac25c80090136027c0134017802205e40dc800102d205bc01780ed0322070c0188007009e00d403a80cb014200ac00d8017008a193c0b58a07067d006e00880750f8a058c001401782f2004403a80a1000e06e40008169005e070c018801b02d612e419f8231052627cc4ad801703ca1f3c02b86bf0d86007414782c32535006e0c88029009a012c07e82630f920f1400d8f5f1ea63d3c4828f7c803703d47df8fdd1f4e3e744828fde80130044004400587c605e4002800b0062006c00f80cb079a0f6436487c70066037c09b813f021a0a9c0a292490b1e01bc4ce40338022053c0cc813511aa0844069878913e200cc02480fc803f0044002814f008e0bea00dc01102f200140a782fb041a00c40f4926d0b7a1a94082955507e20ff411a8277006609c404b82cf1fb6041c155400b802200c40058005029e006c00f81e90b7a1a9403980db07e2025c08383e3021e0bea00fc011001600140a7801e803700440058005029e006c00fc0bd00623f2417d401b8022002c002814f0786004403b800b000a053c092803103220834023807b019e0f341ec86c90f96007c0cc813504224adc0a2841101ca08340758d0f198e0ae400d8c92803f05e426f802500ee04fc901810d249202dc028833f02f9002e0bc80310016131c03b801f007600dc02380cf246a05dc3e784e5134e043405b8dd305062b7c074833e808f00c40874037802200c4183819100ea053c0508f490b4a062428f810f0022053c0038f490b4a08c403b923300ea02844be80368077007c0fb80311f81007e0058031003e071c011c09d0231007e0088077098e007c04e8139019e0bec05c9235029e03643e7927703a6558200fc01102f2070c03b8031003e0bec017803b025e0c6c905808f0c7e1af40dc8bf90d621b7c0118025010a179451481dd026a009e244812d040e0cca00fc0110062053c7a481730245002e0088179024a00c4000801f0f06070c06481e90b7a1a9445480532aaa01cc20082fb004e053c27f823100760e0cafa923303da15c40d68111001618d403889b90f35007e0088179000200c403d80a1004a011c8c4814f003e01547de81e90d4a074c9ce807080ab07dc7e08053802205e493681050675011e008807b014205dc17d84e309be08340fb8ba5017e07a435280f10162011c06d4051802202740e0807b0266169448a802c809f004417d8177005e067c08a80648077004401d404182f220f419f8220807f00440348075071e179428d80a080771bac7a481e880730044352813501a6235403a80a1007202e44be403982c2093a017c173000100b603d81d8805705e40ce401d80ea0f2a00cc07b0b69005e3b783fa802300c40538011049e028c08c4001800206da008c01101463f22008c0a31f79003e0ba805b0005003610680528017536caaa81670059002623384ac800b1f34006800502ea0f8c1ef8009128e088c021809100d257d413b83ad0f8e03cc1fa40098f9a0034002817507c6088c02180c3012100161f1800f0012001401881350f05001600687cd000a002c07e817700fa007a004c00d0f9a00140bc80110abe03f400580132b1e03f400580090027028c00f400981fa146c004929f0026005c2c28188802f03f4295934a802703f4295807b235d004600687cd000a03f4005800f07be0f641e6817700ea146c294801107e2004c03e812508761e0ca998531076d004e1ec83df065a049421d40118012002c0bb80fd0a36004c17c80108027045c0c4401181fa073c07d816c800b003c00687cd07c609dc1ef83d9079a001400895f50086421ca14800280231f34006800f07c609dc1ef83d904ca001413880c7002226cc9858783020e14acab2401187c609dc3e6800d00060634146801101660242008c03d01ce0a12002c179026a074c06a95f525f6010c0548003031a05c40028236801f003c00883e316350046007800d0f9a03f4004800b07c603740518177006200441ec801c80231f34006800f02f20f8c0bb94db01fa004425592ef0196195429581371ef245447ed9171023a00aa008c00f02ee00343e680fd0a3601d40bc83e301ba028c00580090062490c4db83cd01960fa406f81370f8e07943418150801f05e4007801102ee004c1f1800d0f9a032c06f81bb07be09543c1401382f200441f1800d0f9a046c065813701be3de48a8836922e10046007827704ca004c7f8400f82f2003c00883e304ee0b7456483df0fe60bac06f8ab121f900460078179001a1f3407e83e305ba0bec56487f30a5214aca4d858915620df47ed801101c64082007c3df010a1f34006800f07b209dc13881790026005c001814b2852020c1d98a2e802f06440bc804313660244631806918ba03840fc8b7e802705e4030400f801a1f3400580fd032205e4041807d003e157a006c7cd001e) (ReplayFast.packedGroup 3 0x53c0e9809125f6010c00a820d0406002459387c90b2e08cc00681c5135a2c3200ac0310245003e008806700d207a2004c05300d2240404880430225000e0088179006205dc17d808d010e014c0048003001e043c03d80cb005a1c3c4be80d3026e20f406f90fc801f0bec01880f1021d000e0bc82fb00a6080c10680310006017c4f880df026e43f40f98a01107900260bc82fb021e002400189f114020cfa004c01102f201ec016870f12fa03c4069833e8007061c4a9818b0d12057ca9d400182f200140058031032203b4000802f001200540478003007a084c13c84b9067e003c05a817680070044047800701da)) (q (ReplayFast.packedGroup 2 0x37c00686c901ae1f3c532952105060cfc15f80f0801b033c0bb801300f100260088053134e0834018813508c22354069864f003204f4084810701fa0fcc36487c50f9201fc7988f7d078a03e41f6826302060f247a783a507120262001c00b0062002417d8003041a080c0678b1e8013004400781250062) (q (ReplayFast.packedGroup 1 0xbec0a7800700ea028409280310272004c07e80410f92051c01c83c515962b0c3c08a9c801305e4001800b0062014c4d380cb008e033c0128009026e) (ReplayFast.packedGroup 0 0x310002008c0188fcc8003002c01880050002000c00481230022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30782 : (runProg 6 (evenMask 217) (s30782,get4 s30782 0) p30782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2583 := (m.upC 50 0 [51, 58, 34] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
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
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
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
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h39 h44 h72 h80 h84 h103 h108 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s30782 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 Z3245 128),Z7115,(R u1 Z3 1)⟩,⟨(R u16 Z787 16),Z4519,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1492 93),Z5438,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2360 109),Z6118,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z165 u20 20),Z3540,(R (R Z7379 u44 44) u108 108),(R Z165 u20 20)⟩,⟨(R u84 Z1038 84),Z4936,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5577,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2576 49),(R (R Z6424 u44 44) u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3821,(R (R Z7671 u44 44) u108 108),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1190,Z5104,Z1190,Z1190⟩,⟨(R u109 Z1917 109),Z5721,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2782,Z6614,Z2782,Z2782⟩⟩,⟨⟨Z556,Z4203,Z556,Z556⟩,⟨Z1358,Z5233,Z1358,Z1358⟩,⟨Z2161,Z5842,Z2161,Z2161⟩,⟨Z2965,Z6887,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u128 (R u124 Z3307 124) 128),(R (R Z7154 u44 44) u108 108),(R u65 Z29 65)⟩,⟨Z883,(R (R Z4592 u39 39) u103 103),Z883,Z883⟩,⟨(R u29 Z1508 29),(R (R Z5473 u39 39) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2421 109),Z6180,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z244,Z3615,Z7567,Z244⟩,⟨Z1101,Z4987,Z1101,Z1101⟩,⟨Z1755,(R (R Z5617 u39 39) u103 103),Z1755,Z1755⟩,⟨(R u113 Z2614 113),(R (R Z6466 u44 44) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z472,Z3873,(R (R Z7712 u44 44) u108 108),Z472⟩,⟨(R u8 Z1211 8),Z5141,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1956,Z5745,Z1956,Z1956⟩,⟨Z2831,Z6674,Z2831,Z2831⟩⟩,⟨⟨(R u16 Z577 16),Z4314,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1406,Z5258,Z1406,Z1406⟩,⟨(R Z2212 u44 44),Z5964,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3012,Z6959,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3359,(R (R Z7250 u44 44) u108 108),(R u65 Z64 65)⟩,⟨(R Z958 u20 20),(R (R Z4647 u39 39) u103 103),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u29 Z1555 29),Z5502,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2512 113),Z6260,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3675,(R (R Z7605 u44 44) u108 108),(R Z295 u72 72)⟩,⟨Z1134,Z5028,Z1134,Z1134⟩,⟨(R Z1813 u103 103),Z5648,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u124 Z2668 124),(R (R Z6508 u44 44) u108 108),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z501,Z4078,Z7754,Z501⟩,⟨Z1254,(R (R Z5171 u39 39) u103 103),Z1254,Z1254⟩,⟨Z1976,Z5785,Z1976,Z1976⟩,⟨Z2856,(R (R Z6757 u44 44) u108 108),Z2856,Z2856⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4366,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1442,Z5284,Z1442,Z1442⟩,⟨(R u45 Z2302 45),Z6012,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 Z3080 124),Z6987,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3489,Z7341,(R u1 Z102 1)⟩,⟨(R u84 Z1021 84),Z4910,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u93 Z1593 93),Z5541,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2529 49),(R (R Z6376 u44 44) u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3762,(R (R Z7645 u44 44) u108 108),(R Z352 u103 103)⟩,⟨Z1154,Z5062,Z1154,Z1154⟩,⟨Z1848,(R (R Z5682 u39 39) u103 103),Z1848,Z1848⟩,⟨Z2748,Z6564,Z2748,Z2748⟩⟩,⟨⟨Z531,Z4147,(R (R Z7799 u44 44) u108 108),Z531⟩,⟨Z1327,Z5211,Z1327,Z1327⟩,⟨(R (R Z2080 u72 72) u103 103),Z5809,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2882,Z6834,Z2882,Z2882⟩⟩,⟨⟨(R u16 Z731 16),(R (R Z4438 u39 39) u103 103),(R u16 Z731 16),(R u16 Z731 16)⟩,⟨(R u124 Z1458 124),Z5306,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2325 109),Z6068,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3179 u64 64),Z7022,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u128 Z3293 128),Z7129,(R u1 Z12 1)⟩,⟨(R u16 (R u8 Z792 8) 16),(R (R Z4524 u39 39) u103 103),(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u93 Z1496 93),Z5443,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2364 109),Z6126,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u84 Z181 84),Z3566,(R (R Z7505 u44 44) u108 108),(R u84 Z181 84)⟩,⟨(R u29 Z1044 29),Z4962,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5586,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2583,Z6434,Z2583,Z2583⟩⟩,⟨⟨(R u1 Z408 1),Z3827,Z7679,(R u1 Z408 1)⟩,⟨Z1195,Z5113,Z1195,Z1195⟩,⟨Z1936,(R (R Z5726 u39 39) u103 103),Z1936,Z1936⟩,⟨Z2786,(R (R Z6630 u44 44) u108 108),Z2786,Z2786⟩⟩,⟨⟨Z561,Z4219,Z561,Z561⟩,⟨Z1369,(R (R Z5239 u39 39) u103 103),Z1369,Z1369⟩,⟨Z2179,Z5852,Z2179,Z2179⟩,⟨(R u124 Z2975 124),Z6892,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨Z35,(R u128 Z3314 128),(R (R Z7181 u44 44) u108 108),Z35⟩,⟨(R Z906 u20 20),(R (R Z4622 u39 39) u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1528 93),(R (R Z5481 u39 39) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u128 Z2469 128),Z6188,(R u128 Z2469 128),(R u128 Z2469 128)⟩⟩,⟨⟨(R u8 Z262 8),Z3632,Z7576,(R u8 Z262 8)⟩,⟨Z1111,Z5000,Z1111,Z1111⟩,⟨Z1761,Z5623,Z1761,Z1761⟩,⟨Z2626,Z6473,Z2626,Z2626⟩⟩,⟨⟨Z482,Z3877,(R (R Z7734 u44 44) u108 108),Z482⟩,⟨(R u8 Z1221 8),Z5147,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1962,Z5752,Z1962,Z1962⟩,⟨(R Z2837 u103 103),Z6696,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z594,Z4322,Z594,Z594⟩,⟨Z1410,Z5263,Z1410,Z1410⟩,⟨Z2232,Z5982,Z2232,Z2232⟩,⟨(R Z3023 u60 60),Z6966,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3393,(R (R Z7272 u44 44) u108 108),(R u65 Z68 65)⟩,⟨(R u84 Z968 84),Z4675,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u29 Z1565 29),Z5521,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2516 113),Z6276,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3710,(R (R Z7613 u44 44) u108 108),(R Z299 u72 72)⟩,⟨Z1139,(R (R Z5032 u39 39) u103 103),Z1139,Z1139⟩,⟨Z1818,Z5656,Z1818,Z1818⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6534,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z506,(R (R Z4092 u39 39) u103 103),Z7771,Z506⟩,⟨(R u93 Z1287 93),Z5176,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u8 Z2043 8),(R (R Z5791 u39 39) u103 103),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R Z2866 u64 64),Z6770,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u16 Z682 16),Z4388,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u124 Z1446 124),(R (R Z5288 u39 39) u103 103),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2313 109),Z6030,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z7001,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3496,(R (R Z7355 u44 44) u108 108),(R u65 Z116 65)⟩,⟨(R u84 Z1025 84),Z4916,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1606,Z5553,Z1606,Z1606⟩,⟨(R u113 Z2549 113),Z6386,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3773,Z7654,(R u16 (R u8 Z358 8) 16)⟩,⟨Z1167,Z5067,Z1167,Z1167⟩,⟨Z1856,Z5688,Z1856,Z1856⟩,⟨Z2757,(R (R Z6576 u44 44) u108 108),Z2757,Z2757⟩⟩,⟨⟨Z539,(R (R Z4159 u39 39) u103 103),Z7804,Z539⟩,⟨Z1341,Z5216,Z1341,Z1341⟩,⟨(R u45 Z2084 45),(R (R Z5821 u39 39) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2889,(R (R Z6849 u44 44) u108 108),Z2889,Z2889⟩⟩,⟨⟨(R Z772 u80 80),Z4454,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1473 29),Z5418,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2330 45),(R (R Z6076 u44 44) u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3183,Z7087,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z3298 128),(R (R Z7145 u44 44) u108 108),(R u65 Z21 65)⟩,⟨(R u16 Z796 16),Z4538,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1500,(R (R Z5456 u39 39) u103 103),Z1500,Z1500⟩,⟨(R u45 Z2385 45),Z6136,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R Z189 u72 72),Z3582,(R (R Z7524 u44 44) u108 108),(R Z189 u72 72)⟩,⟨(R u93 Z1070 93),Z4968,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1727,Z5599,Z1727,Z1727⟩,⟨(R u49 Z2590 49),Z6449,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3847,Z7695,(R u65 Z441 65)⟩,⟨Z1199,Z5127,Z1199,Z1199⟩,⟨Z1945,(R (R Z5731 u39 39) u103 103),Z1945,Z1945⟩,⟨Z2796,(R (R Z6640 u44 44) u108 108),Z2796,Z2796⟩⟩,⟨⟨Z565,Z4233,Z565,Z565⟩,⟨Z1380,Z5247,Z1380,Z1380⟩,⟨(R Z2183 u108 108),Z5868,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z2985 124),Z6897,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3325,Z7227,(R u1 Z39 1)⟩,⟨(R u84 Z922 84),(R (R Z4630 u39 39) u103 103),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1532 93),Z5489,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2491 49),(R (R Z6208 u44 44) u108 108),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z281,Z3642,Z7589,Z281⟩,⟨Z1118,Z5005,Z1118,Z1118⟩,⟨Z1773,(R (R Z5628 u39 39) u103 103),Z1773,Z1773⟩,⟨(R Z2649 u60 60),Z6478,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z489,Z3881,Z7742,Z489⟩,⟨Z1231,Z5160,Z1231,Z1231⟩,⟨Z1967,(R (R Z5766 u39 39) u103 103),Z1967,Z1967⟩,⟨Z2841,(R (R Z6724 u44 44) u108 108),Z2841,Z2841⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4338 u39 39) u103 103),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1416,(R (R Z5269 u39 39) u103 103),Z1416,Z1416⟩,⟨(R Z2238 u108 108),Z5992,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3030 124),(R (R Z6975 u44 44) u108 108),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨Z87,Z3427,Z7312,Z87⟩,⟨Z979,Z4703,Z979,Z979⟩,⟨(R u29 Z1569 29),Z5530,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2520 113),Z6352,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z326 u39 39),Z3722,Z7623,(R Z326 u39 39)⟩,⟨Z1143,Z5038,Z1143,Z1143⟩,⟨Z1824,Z5662,Z1824,Z1824⟩,⟨(R u113 Z2713 113),(R (R Z6544 u44 44) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z510,Z4123,(R (R Z7778 u44 44) u108 108),Z510⟩,⟨Z1304,Z5181,Z1304,Z1304⟩,⟨(R u8 Z2048 8),Z5796,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2872,Z6809,Z2872,Z2872⟩⟩,⟨⟨Z715,Z4402,Z715,Z715⟩,⟨(R u84 Z1450 84),Z5294,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2317 109),Z6048,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3105,Z7010,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3503,Z7364,(R u65 Z126 65)⟩,⟨(R u84 Z1029 84),Z4922,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u128 Z1641 128),(R (R Z5561 u39 39) u103 103),(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u113 Z2553 113),Z6402,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3795,Z7661,(R u16 (R u8 Z362 8) 16)⟩,⟨Z1173,Z5072,Z1173,Z1173⟩,⟨(R Z1865 u108 108),(R (R Z5709 u39 39) u103 103),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2770,Z6586,Z2770,Z2770⟩⟩,⟨⟨Z544,Z4174,(R (R Z7819 u44 44) u108 108),Z544⟩,⟨Z1348,Z5221,Z1348,Z1348⟩,⟨(R u109 Z2121 109),(R (R Z5826 u39 39) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2928 113),Z6860,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4476,(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u93 Z1484 93),Z5427,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2334 45),Z6084,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3209,(R (R Z7100 u44 44) u108 108),Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 (R u124 Z3302 124) 128),Z7149,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4560 u39 39) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1504 29),Z5462,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2409 109),Z6150,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3594,(R (R Z7547 u44 44) u108 108),(R u65 Z226 65)⟩,⟨(R u93 Z1083 93),Z4980,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1749,Z5603,Z1749,Z1749⟩,⟨(R u113 Z2604 113),Z6458,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z455,Z3857,Z7701,Z455⟩,⟨(R u8 Z1204 8),Z5136,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1950,Z5737,Z1950,Z1950⟩,⟨Z2817,Z6656,Z2817,Z2817⟩⟩,⟨⟨(R u16 Z570 16),Z4239,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1394,Z5253,Z1394,Z1394⟩,⟨(R Z2188 u108 108),Z5954,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2991,Z6947,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3339,Z7235,(R u1 Z44 1)⟩,⟨Z927,(R (R Z4635 u39 39) u103 103),Z927,Z927⟩,⟨(R u93 Z1536 93),Z5495,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2508 113),Z6238,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z291,Z3668,(R (R Z7598 u44 44) u108 108),Z291⟩,⟨Z1128,Z5011,Z1128,Z1128⟩,⟨Z1799,Z5639,Z1799,Z1799⟩,⟨(R (R Z2653 u20 20) u60 60),Z6486,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z497,Z3885,(R (R Z7749 u44 44) u108 108),Z497⟩,⟨(R u84 Z1240 84),(R (R Z5166 u39 39) u103 103),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1972,Z5779,Z1972,Z1972⟩,⟨Z2847,Z6743,Z2847,Z2847⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4356,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R (R Z1437 u20 20) u60 60),Z5279,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u45 Z2297 45),(R (R Z6002 u44 44) u108 108),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3034 124),Z6979,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3462,Z7324,(R u1 Z91 1)⟩,⟨(R u84 Z1017 84),Z4904,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u93 Z1583 93),Z5536,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2524 49),Z6360,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3756,Z7639,(R (R Z348 u72 72) u103 103)⟩,⟨Z1147,Z5052,Z1147,Z1147⟩,⟨Z1831,Z5671,Z1831,Z1831⟩,⟨Z2731,Z6552,Z2731,Z2731⟩⟩,⟨⟨Z519,Z4136,Z7783,Z519⟩,⟨Z1316,Z5186,Z1316,Z1316⟩,⟨Z2068,Z5801,Z2068,Z2068⟩,⟨(R u128 Z2877 128),Z6824,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R Z721 u80 80),Z4422,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5299,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u109 Z2321 109),Z6056,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7017 u44 44) u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3528,Z7371,(R u65 Z130 65)⟩,⟨(R u84 Z1034 84),(R (R Z4929 u39 39) u103 103),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1659,Z5568,Z1659,Z1659⟩,⟨(R u113 Z2557 113),Z6412,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z3811,(R (R Z7667 u44 44) u108 108),(R u16 (R u8 Z367 8) 16)⟩,⟨Z1182,Z5096,Z1182,Z1182⟩,⟨(R Z1870 u108 108),(R (R Z5717 u39 39) u103 103),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2778,(R (R Z6601 u44 44) u108 108),Z2778,Z2778⟩⟩,⟨⟨Z548,Z4186,(R (R Z7824 u44 44) u108 108),Z548⟩,⟨Z1354,Z5228,Z1354,Z1354⟩,⟨Z2156,(R (R Z5831 u39 39) u103 103),Z2156,Z2156⟩,⟨Z2942,(R (R Z6865 u44 44) u108 108),Z2942,Z2942⟩⟩,⟨⟨(R u16 Z783 16),Z4494,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1488 93),Z5434,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2356 109),Z6096,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3234 u64 64),(R (R Z7111 u44 44) u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u128 Z3246 128),Z7116,(R u1 Z5 1)⟩,⟨(R u16 (R u8 Z788 8) 16),(R (R Z4521 u39 39) u103 103),(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨(R u93 Z1493 93),Z5439,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2361 109),Z6120,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u84 Z175 84),Z3546,(R (R Z7494 u44 44) u108 108),(R u84 Z175 84)⟩,⟨(R u84 Z1039 84),Z4954,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5579,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2577 49),Z6428,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u8 Z372 8),Z3823,Z7673,(R u8 Z372 8)⟩,⟨Z1192,(R (R Z5107 u39 39) u103 103),Z1192,Z1192⟩,⟨(R Z1920 u103 103),Z5723,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2783,Z6616,Z2783,Z2783⟩⟩,⟨⟨Z557,Z4210,Z557,Z557⟩,⟨Z1359,Z5234,Z1359,Z1359⟩,⟨Z2170,Z5843,Z2170,Z2170⟩,⟨(R Z2967 u60 60),Z6888,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u128 (R u124 Z3308 124) 128),(R (R Z7156 u44 44) u108 108),(R u65 Z30 65)⟩,⟨Z900,Z4595,Z900,Z900⟩,⟨(R u29 Z1509 29),Z5474,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2424 109),Z6184,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z247,Z3617,Z7570,Z247⟩,⟨Z1102,Z4991,Z1102,Z1102⟩,⟨Z1756,Z5619,Z1756,Z1756⟩,⟨(R u113 Z2615 113),(R (R Z6468 u44 44) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z475,Z3874,(R (R Z7713 u44 44) u108 108),Z475⟩,⟨(R u8 Z1215 8),Z5143,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1957,Z5746,Z1957,Z1957⟩,⟨(R Z2834 u103 103),Z6676,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z579,Z4315,Z579,Z579⟩,⟨Z1407,Z5259,Z1407,Z1407⟩,⟨Z2229,Z5968,Z2229,Z2229⟩,⟨Z3016,Z6960,Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3375,(R (R Z7258 u44 44) u108 108),(R u65 Z65 65)⟩,⟨(R Z959 u20 20),Z4655,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u29 Z1556 29),Z5505,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2513 113),(R (R Z6266 u44 44) u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3677,Z7607,(R Z296 u72 72)⟩,⟨Z1136,(R (R Z5029 u39 39) u103 103),Z1136,Z1136⟩,⟨(R Z1814 u103 103),Z5653,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6520,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z502,Z4079,Z7759,Z502⟩,⟨(R u29 Z1255 29),Z5172,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2030,Z5788,Z2030,Z2030⟩,⟨Z2859,Z6759,Z2859,Z2859⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4370,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u124 Z1443 124),(R (R Z5285 u39 39) u103 103),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2303 45),Z6016,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3082 124),Z6993,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3491,Z7343,(R u1 Z103 1)⟩,⟨(R u84 Z1022 84),Z4911,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u93 Z1594 93),(R (R Z5543 u39 39) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2530 49),Z6378,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u8 Z354 8),Z3763,Z7647,(R u8 Z354 8)⟩,⟨Z1155,Z5064,Z1155,Z1155⟩,⟨Z1850,(R (R Z5683 u39 39) u103 103),Z1850,Z1850⟩,⟨Z2749,Z6570,Z2749,Z2749⟩⟩,⟨⟨Z532,Z4155,(R (R Z7800 u44 44) u108 108),Z532⟩,⟨Z1329,Z5213,Z1329,Z1329⟩,⟨(R (R Z2081 u72 72) u103 103),Z5810,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u128 Z2883 128),Z6835,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨Z750,(R (R Z4439 u39 39) u103 103),Z750,Z750⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5308,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u109 Z2326 109),Z6070,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3180 u64 64),Z7027,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u128 (R u124 Z3295 124) 128),(R (R Z7130 u44 44) u108 108),(R u1 Z18 1)⟩,⟨(R u16 Z793 16),Z4527,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1497 93),Z5449,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2365 109),Z6128,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z182,Z3572,Z7507,Z182⟩,⟨(R u29 Z1050 29),Z4964,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1712,Z5587,Z1712,Z1712⟩,⟨(R u49 Z2587 49),Z6436,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z429,Z3829,Z7683,Z429⟩,⟨Z1196,Z5115,Z1196,Z1196⟩,⟨Z1937,(R (R Z5727 u39 39) u103 103),Z1937,Z1937⟩,⟨Z2787,(R (R Z6632 u44 44) u108 108),Z2787,Z2787⟩⟩,⟨⟨Z562,(R (R Z4222 u39 39) u103 103),Z562,Z562⟩,⟨Z1370,Z5242,Z1370,Z1370⟩,⟨Z2180,Z5853,Z2180,Z2180⟩,⟨(R u124 Z2976 124),(R (R Z6894 u44 44) u108 108),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3318,Z7203,(R u1 Z36 1)⟩,⟨(R Z907 u20 20),(R (R Z4623 u39 39) u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1529 93),(R (R Z5482 u39 39) u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u128 Z2475 128),Z6192,(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨(R u8 Z263 8),Z3633,Z7578,(R u8 Z263 8)⟩,⟨Z1114,Z5002,Z1114,Z1114⟩,⟨Z1762,(R (R Z5625 u39 39) u103 103),Z1762,Z1762⟩,⟨Z2628,Z6474,Z2628,Z2628⟩⟩,⟨⟨Z485,Z3878,Z7738,Z485⟩,⟨(R Z1223 u20 20),(R (R Z5149 u39 39) u103 103),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z1963,Z5760,Z1963,Z1963⟩,⟨(R Z2838 u103 103),Z6704,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z599,Z4326,Z599,Z599⟩,⟨Z1411,Z5264,Z1411,Z1411⟩,⟨Z2235,Z5984,Z2235,Z2235⟩,⟨(R u124 Z3026 124),Z6972,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3395,(R (R Z7273 u44 44) u108 108),(R u65 Z69 65)⟩,⟨(R u84 Z969 84),Z4694,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u29 Z1566 29),Z5522,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2517 113),Z6280,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z300,Z3716,(R (R Z7614 u44 44) u108 108),Z300⟩,⟨Z1140,(R (R Z5034 u39 39) u103 103),Z1140,Z1140⟩,⟨Z1819,Z5658,Z1819,Z1819⟩,⟨(R u49 Z2682 49),Z6538,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z507,Z4102,Z7772,Z507⟩,⟨(R u93 Z1292 93),Z5177,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2044,(R (R Z5792 u39 39) u103 103),Z2044,Z2044⟩,⟨Z2867,(R (R Z6772 u44 44) u108 108),Z2867,Z2867⟩⟩,⟨⟨(R u16 Z685 16),(R (R Z4391 u39 39) u103 103),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u84 Z1447 84),(R (R Z5290 u39 39) u103 103),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2314 109),Z6034,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u128 (R u124 Z3091 124) 128),(R (R Z7002 u44 44) u108 108),(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3498,Z7357,(R u65 Z117 65)⟩,⟨(R u84 Z1026 84),Z4917,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u16 Z1623 16),Z5554,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2550 113),Z6388,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u8 Z359 8),Z3774,Z7655,(R u8 Z359 8)⟩,⟨Z1169,Z5068,Z1169,Z1169⟩,⟨Z1857,Z5698,Z1857,Z1857⟩,⟨Z2764,Z6580,Z2764,Z2764⟩⟩,⟨⟨Z541,Z4163,Z7808,Z541⟩,⟨Z1343,Z5217,Z1343,Z1343⟩,⟨(R u109 Z2110 109),(R (R Z5822 u39 39) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u49 Z2895 49),(R (R Z6856 u44 44) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z773 u80 80),Z4456,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1474 29),Z5420,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2331 45),Z6078,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u128 Z3195 128),(R (R Z7088 u44 44) u108 108),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 Z3299 128),Z7146,(R u65 Z22 65)⟩,⟨(R u16 (R u8 Z797 8) 16),Z4547,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u29 Z1501 29),Z5457,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2394 45),Z6138,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z194,Z3585,(R (R Z7532 u44 44) u108 108),Z194⟩,⟨(R u93 Z1076 93),(R (R Z4971 u39 39) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1735,(R (R Z5600 u39 39) u103 103),Z1735,Z1735⟩,⟨(R u49 Z2591 49),Z6451,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3850,(R (R Z7698 u44 44) u108 108),(R u65 Z446 65)⟩,⟨Z1200,(R (R Z5130 u39 39) u103 103),Z1200,Z1200⟩,⟨Z1946,Z5733,Z1946,Z1946⟩,⟨Z2802,(R (R Z6644 u44 44) u108 108),Z2802,Z2802⟩⟩,⟨⟨(R u16 Z566 16),Z4234,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1382,Z5249,Z1382,Z1382⟩,⟨(R Z2184 u108 108),Z5874,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z2986 124),Z6907,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3328,Z7230,(R u1 Z41 1)⟩,⟨(R u84 Z923 84),(R (R Z4631 u39 39) u103 103),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1533 93),Z5490,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2505 49),Z6212,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z282,Z3644,(R (R Z7590 u44 44) u108 108),Z282⟩,⟨Z1119,Z5007,Z1119,Z1119⟩,⟨Z1774,(R (R Z5630 u39 39) u103 103),Z1774,Z1774⟩,⟨(R (R Z2650 u20 20) u60 60),Z6480,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z491,Z3882,Z7743,Z491⟩,⟨(R u84 Z1232 84),Z5161,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1968,(R (R Z5767 u39 39) u103 103),Z1968,Z1968⟩,⟨Z2843,Z6726,Z2843,Z2843⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4340 u39 39) u103 103),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1419,Z5272,Z1419,Z1419⟩,⟨(R Z2239 u108 108),Z5996,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z3031 124),Z6976,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨Z88,Z3451,(R (R Z7313 u44 44) u108 108),Z88⟩,⟨Z980,Z4706,Z980,Z980⟩,⟨(R u93 Z1580 93),Z5531,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2521 113),Z6354,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z340,Z3733,Z7635,Z340⟩,⟨Z1144,Z5040,Z1144,Z1144⟩,⟨Z1825,(R (R Z5664 u39 39) u103 103),Z1825,Z1825⟩,⟨(R u113 Z2714 113),Z6546,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z511,Z4130,(R (R Z7779 u44 44) u108 108),Z511⟩,⟨Z1307,Z5182,Z1307,Z1307⟩,⟨(R u8 Z2049 8),Z5797,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u128 Z2874 128),(R (R Z6811 u44 44) u108 108),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R Z718 u80 80),Z4406,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1451,Z5296,Z1451,Z1451⟩,⟨(R u109 Z2318 109),Z6050,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7011,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3505,Z7365,(R u65 Z127 65)⟩,⟨(R u84 Z1030 84),Z4923,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u128 Z1647 128),(R (R Z5562 u39 39) u103 103),(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u113 Z2554 113),Z6404,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u8 Z363 8),Z3797,Z7662,(R u8 Z363 8)⟩,⟨Z1177,Z5088,Z1177,Z1177⟩,⟨(R Z1866 u108 108),Z5712,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2773,Z6588,Z2773,Z2773⟩⟩,⟨⟨Z545,Z4175,(R (R Z7820 u44 44) u108 108),Z545⟩,⟨Z1349,Z5223,Z1349,Z1349⟩,⟨(R u109 Z2122 109),(R (R Z5827 u39 39) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2933 113),Z6861,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u16 Z780 16),Z4478,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1485 93),Z5431,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2335 45),Z6086,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3211,Z7108,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u128 (R u124 Z3303 124) 128),Z7150,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4568,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1505 29),Z5463,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2411 109),Z6154,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3596,(R (R Z7548 u44 44) u108 108),(R u65 Z227 65)⟩,⟨(R u93 Z1088 93),Z4982,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1750,Z5604,Z1750,Z1750⟩,⟨(R u113 Z2605 113),Z6460,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z459,Z3861,(R (R Z7705 u44 44) u108 108),Z459⟩,⟨Z1205,Z5138,Z1205,Z1205⟩,⟨Z1951,Z5739,Z1951,Z1951⟩,⟨Z2820,Z6660,Z2820,Z2820⟩⟩,⟨⟨(R u16 Z571 16),Z4246,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1400,Z5254,Z1400,Z1400⟩,⟨Z2189,Z5956,Z2189,Z2189⟩,⟨Z2997,Z6951,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3351,Z7236,(R u1 Z45 1)⟩,⟨Z934,(R (R Z4642 u39 39) u103 103),Z934,Z934⟩,⟨Z1552,Z5498,Z1552,Z1552⟩,⟨(R u113 Z2509 113),Z6244,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z292,Z3671,Z7599,Z292⟩,⟨Z1131,(R (R Z5013 u39 39) u103 103),Z1131,Z1131⟩,⟨Z1800,Z5643,Z1800,Z1800⟩,⟨(R (R Z2654 u20 20) u60 60),Z6488,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z498,Z3886,(R (R Z7750 u44 44) u108 108),Z498⟩,⟨Z1242,(R (R Z5167 u39 39) u103 103),Z1242,Z1242⟩,⟨Z1973,Z5781,Z1973,Z1973⟩,⟨Z2850,Z6744,Z2850,Z2850⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4362,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1438 u20 20) u60 60),Z5280,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u45 Z2298 45),(R (R Z6004 u44 44) u108 108),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3035 124),Z6983,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3464,Z7332,(R u1 Z92 1)⟩,⟨(R u84 Z1018 84),Z4906,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u93 Z1590 93),Z5537,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2525 49),Z6362,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3758,Z7640,(R (R Z349 u72 72) u103 103)⟩,⟨Z1148,Z5053,Z1148,Z1148⟩,⟨Z1834,Z5675,Z1834,Z1834⟩,⟨Z2734,Z6554,Z2734,Z2734⟩⟩,⟨⟨Z522,Z4138,Z7787,Z522⟩,⟨Z1321,Z5188,Z1321,Z1321⟩,⟨Z2073,Z5803,Z2073,Z2073⟩,⟨Z2878,Z6825,Z2878,Z2878⟩⟩,⟨⟨Z722,Z4427,Z722,Z722⟩,⟨(R u124 Z1455 124),Z5302,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2322 109),Z6058,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7018 u44 44) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨Z139,Z3531,Z7372,Z139⟩,⟨(R u84 Z1035 84),Z4932,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5571,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2558 113),Z6416,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z3813,(R (R Z7668 u44 44) u108 108),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1183,Z5097,Z1183,Z1183⟩,⟨(R Z1894 u39 39),Z5718,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2779,(R (R Z6602 u44 44) u108 108),Z2779,Z2779⟩⟩,⟨⟨Z550,Z4187,(R (R Z7825 u44 44) u108 108),Z550⟩,⟨Z1355,Z5229,Z1355,Z1355⟩,⟨(R Z2157 u44 44),(R (R Z5833 u39 39) u103 103),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2946,(R (R Z6866 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨(R u16 Z784 16),Z4498,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1489 93),(R (R Z5435 u39 39) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2357 109),Z6102,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3235 u64 64),Z7112,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3263,Z7120,(R u1 Z9 1)⟩,⟨(R u16 Z790 16),(R (R Z4522 u39 39) u103 103),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1494 93),Z5441,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2362 109),Z6122,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z176,Z3547,Z7501,Z176⟩,⟨(R u84 Z1040 84),Z4955,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5580,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2578 49),Z6430,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3825,Z7674,(R u16 (R u8 Z373 8) 16)⟩,⟨Z1193,Z5110,Z1193,Z1193⟩,⟨Z1924,Z5724,Z1924,Z1924⟩,⟨Z2784,Z6620,Z2784,Z2784⟩⟩,⟨⟨Z559,Z4211,Z559,Z559⟩,⟨Z1360,Z5236,Z1360,Z1360⟩,⟨Z2171,Z5845,Z2171,Z2171⟩,⟨(R Z2968 u60 60),Z6889,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u128 (R u124 Z3309 124) 128),Z7163,(R u65 Z32 65)⟩,⟨Z901,Z4603,Z901,Z901⟩,⟨(R u29 Z1510 29),Z5475,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2435,Z6185,Z2435,Z2435⟩⟩,⟨⟨(R u8 Z250 8),Z3619,(R (R Z7571 u44 44) u108 108),(R u8 Z250 8)⟩,⟨Z1107,Z4997,Z1107,Z1107⟩,⟨Z1759,Z5620,Z1759,Z1759⟩,⟨(R u113 Z2616 113),Z6470,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z478,Z3875,(R (R Z7714 u44 44) u108 108),Z478⟩,⟨Z1216,Z5144,Z1216,Z1216⟩,⟨Z1960,Z5748,Z1960,Z1960⟩,⟨Z2835,Z6680,Z2835,Z2835⟩⟩,⟨⟨(R u16 Z582 16),Z4316,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1408,(R (R Z5260 u39 39) u103 103),Z1408,Z1408⟩,⟨Z2230,Z5976,Z2230,Z2230⟩,⟨Z3018,Z6963,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3385,(R (R Z7265 u44 44) u108 108),(R u65 Z66 65)⟩,⟨(R Z960 u20 20),Z4658,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u29 Z1557 29),(R (R Z5513 u39 39) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2514 113),(R (R Z6268 u44 44) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3707,Z7608,(R Z297 u72 72)⟩,⟨Z1137,(R (R Z5030 u39 39) u103 103),Z1137,Z1137⟩,⟨Z1815,Z5654,Z1815,Z1815⟩,⟨(R u124 (R u84 Z2672 84) 124),Z6524,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨Z503,(R (R Z4090 u39 39) u103 103),Z7760,Z503⟩,⟨(R u93 Z1281 93),Z5173,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2041,(R (R Z5789 u39 39) u103 103),Z2041,Z2041⟩,⟨(R Z2864 u64 64),Z6766,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4374,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u84 Z1444 84),(R (R Z5286 u39 39) u103 103),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2306 45),Z6020,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u128 (R u124 Z3083 124) 128),(R (R Z6994 u44 44) u108 108),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3493,(R (R Z7346 u44 44) u108 108),(R u1 Z104 1)⟩,⟨(R u84 Z1023 84),Z4912,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u93 Z1595 93),Z5546,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2531 49),Z6382,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3765,Z7652,(R u16 (R u8 Z355 8) 16)⟩,⟨Z1158,(R (R Z5065 u39 39) u103 103),Z1158,Z1158⟩,⟨Z1851,(R (R Z5685 u39 39) u103 103),Z1851,Z1851⟩,⟨Z2750,Z6572,Z2750,Z2750⟩⟩,⟨⟨Z533,Z4156,(R (R Z7801 u44 44) u108 108),Z533⟩,⟨Z1330,(R (R Z5214 u39 39) u103 103),Z1330,Z1330⟩,⟨(R Z2082 u72 72),(R (R Z5818 u39 39) u103 103),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2885,(R (R Z6841 u44 44) u108 108),Z2885,Z2885⟩⟩,⟨⟨Z767,Z4450,Z767,Z767⟩,⟨(R u29 Z1468 29),Z5309,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2328 109),Z6072,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3181 u64 64),(R (R Z7061 u44 44) u108 108),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u128 (R u124 Z3296 124) 128),Z7132,(R u65 Z19 65)⟩,⟨(R u16 (R u8 Z794 8) 16),Z4530,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u93 Z1498 93),Z5452,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2382,Z6130,Z2382,Z2382⟩⟩,⟨⟨(R u84 Z183 84),Z3575,(R (R Z7515 u44 44) u108 108),(R u84 Z183 84)⟩,⟨(R u29 Z1051 29),Z4965,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1723,Z5588,Z1723,Z1723⟩,⟨(R u49 Z2588 49),Z6440,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3830,Z7688,(R u65 Z434 65)⟩,⟨Z1197,Z5116,Z1197,Z1197⟩,⟨Z1940,(R (R Z5728 u39 39) u103 103),Z1940,Z1940⟩,⟨Z2789,(R (R Z6634 u44 44) u108 108),Z2789,Z2789⟩⟩,⟨⟨Z563,(R (R Z4223 u39 39) u103 103),Z563,Z563⟩,⟨Z1375,Z5243,Z1375,Z1375⟩,⟨Z2181,Z5864,Z2181,Z2181⟩,⟨(R u124 Z2983 124),Z6895,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3319,Z7211,(R u1 Z37 1)⟩,⟨(R u84 Z920 84),(R (R Z4626 u39 39) u103 103),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1530 93),(R (R Z5483 u39 39) u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6194,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z267,Z3639,(R (R Z7581 u44 44) u108 108),Z267⟩,⟨Z1116,Z5003,Z1116,Z1116⟩,⟨Z1763,(R (R Z5626 u39 39) u103 103),Z1763,Z1763⟩,⟨Z2634,Z6476,Z2634,Z2634⟩⟩,⟨⟨Z486,Z3879,Z7739,Z486⟩,⟨(R u84 Z1228 84),(R (R Z5157 u39 39) u103 103),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1964,(R (R Z5763 u39 39) u103 103),Z1964,Z1964⟩,⟨(R Z2839 u103 103),Z6719,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z605,Z4334,Z605,Z605⟩,⟨Z1413,Z5266,Z1413,Z1413⟩,⟨(R Z2236 u108 108),Z5988,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3028 124),Z6973,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3401,(R (R Z7274 u44 44) u108 108),(R u65 Z70 65)⟩,⟨(R u84 Z970 84),Z4696,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u29 Z1567 29),Z5525,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2518 113),Z6284,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u8 Z305 8),Z3718,(R (R Z7615 u44 44) u108 108),(R u8 Z305 8)⟩,⟨Z1141,(R (R Z5035 u39 39) u103 103),Z1141,Z1141⟩,⟨Z1821,Z5659,Z1821,Z1821⟩,⟨(R u49 Z2694 49),Z6540,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z508,Z4103,(R (R Z7776 u44 44) u108 108),Z508⟩,⟨(R u93 Z1293 93),Z5178,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u8 Z2045 8),(R (R Z5794 u39 39) u103 103),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u128 Z2868 128),Z6775,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u16 Z686 16),(R (R Z4392 u39 39) u103 103),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u124 (R u84 Z1448 84) 124),(R (R Z5291 u39 39) u103 103),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u109 Z2315 109),Z6036,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z7004,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3500,Z7362,(R u65 Z118 65)⟩,⟨(R u84 Z1027 84),Z4919,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1628 u64 64),(R (R Z5559 u39 39) u103 103),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2551 113),Z6392,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3793,Z7656,(R u8 Z360 8)⟩,⟨Z1171,Z5069,Z1171,Z1171⟩,⟨Z1860,Z5700,Z1860,Z1860⟩,⟨Z2768,Z6582,Z2768,Z2768⟩⟩,⟨⟨Z542,Z4167,Z7809,Z542⟩,⟨Z1345,Z5218,Z1345,Z1345⟩,⟨(R u109 Z2115 109),(R (R Z5823 u39 39) u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u49 Z2908 49),Z6858,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z774 u80 80),Z4462,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1477 29),Z5425,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2332 45),Z6080,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u128 Z3198 128),Z7095,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 Z3300 128),Z7147,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4550,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1502 29),Z5459,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2395 45),(R (R Z6142 u44 44) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3589,(R (R Z7539 u44 44) u108 108),(R u1 Z195 1)⟩,⟨(R u93 Z1077 93),Z4975,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1736,Z5601,Z1736,Z1736⟩,⟨(R u113 Z2602 113),Z6454,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3854,Z7699,(R u65 Z447 65)⟩,⟨Z1201,Z5131,Z1201,Z1201⟩,⟨Z1947,Z5734,Z1947,Z1947⟩,⟨Z2809,(R (R Z6648 u44 44) u108 108),Z2809,Z2809⟩⟩,⟨⟨Z567,Z4235,Z567,Z567⟩,⟨Z1383,(R (R Z5250 u39 39) u103 103),Z1383,Z1383⟩,⟨(R Z2185 u108 108),Z5938,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z2987 124),Z6924,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3333,(R (R Z7231 u44 44) u108 108),(R u1 Z42 1)⟩,⟨(R u84 Z924 84),(R (R Z4632 u39 39) u103 103),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1534 93),Z5493,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2506 113),Z6224,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z283,Z3649,Z7592,Z283⟩,⟨Z1121,Z5008,Z1121,Z1121⟩,⟨(R Z1788 u39 39),(R (R Z5631 u39 39) u103 103),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2651 u20 20),Z6481,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z492,Z3883,Z7744,Z492⟩,⟨(R u84 Z1234 84),Z5163,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1969,Z5769,Z1969,Z1969⟩,⟨Z2844,Z6727,Z2844,Z2844⟩⟩,⟨⟨(R Z615 u108 108),Z4350,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1425,(R (R Z5277 u39 39) u103 103),Z1425,Z1425⟩,⟨(R Z2240 u108 108),Z5998,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z3032 124),Z6977,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3452,Z7320,(R u1 Z89 1)⟩,⟨Z988,Z4714,Z988,Z988⟩,⟨(R u93 Z1581 93),(R (R Z5534 u39 39) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2522,Z6356,Z2522,Z2522⟩⟩,⟨⟨Z343,Z3735,(R (R Z7636 u44 44) u108 108),Z343⟩,⟨Z1145,Z5047,Z1145,Z1145⟩,⟨Z1828,Z5667,Z1828,Z1828⟩,⟨(R u113 Z2719 113),Z6548,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z512,Z4132,(R (R Z7780 u44 44) u108 108),Z512⟩,⟨Z1309,Z5183,Z1309,Z1309⟩,⟨(R u8 Z2050 8),Z5798,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u128 Z2875 128),Z6821,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R Z719 u80 80),Z4408,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u124 Z1452 124),Z5297,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2319 109),Z6052,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7012,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3506,Z7366,(R u65 Z128 65)⟩,⟨(R u84 Z1031 84),Z4926,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u128 Z1650 128),(R (R Z5564 u39 39) u103 103),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u113 Z2555 113),Z6408,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3799,Z7663,(R u16 (R u8 Z364 8) 16)⟩,⟨Z1180,Z5093,Z1180,Z1180⟩,⟨(R Z1868 u108 108),Z5715,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2774,Z6592,Z2774,Z2774⟩⟩,⟨⟨Z546,Z4182,(R (R Z7821 u44 44) u108 108),Z546⟩,⟨Z1350,Z5226,Z1350,Z1350⟩,⟨Z2133,(R (R Z5828 u39 39) u103 103),Z2133,Z2133⟩,⟨(R u113 Z2934 113),(R (R Z6863 u44 44) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4482 u39 39) u103 103),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1486 93),Z5432,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2337 45),Z6088,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3229,Z7109,Z3229,Z3229⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u128 Z3304 128),(R (R Z7152 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4588,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1506 29),Z5468,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2412 109),Z6156,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3613,(R (R Z7549 u44 44) u108 108),(R u65 Z232 65)⟩,⟨Z1091,(R (R Z4983 u39 39) u103 103),Z1091,Z1091⟩,⟨Z1752,Z5606,Z1752,Z1752⟩,⟨(R u113 Z2612 113),Z6462,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z469,Z3866,Z7707,Z469⟩,⟨(R u8 Z1209 8),Z5139,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1953,Z5742,Z1953,Z1953⟩,⟨Z2822,Z6664,Z2822,Z2822⟩⟩,⟨⟨Z573,Z4247,Z573,Z573⟩,⟨Z1402,Z5256,Z1402,Z1402⟩,⟨Z2209,Z5958,Z2209,Z2209⟩,⟨Z2999,(R (R Z6952 u44 44) u108 108),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3355,(R (R Z7241 u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z936,(R (R Z4643 u39 39) u103 103),Z936,Z936⟩,⟨Z1553,Z5499,Z1553,Z1553⟩,⟨(R u113 Z2510 113),Z6248,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z293,Z3672,Z7600,Z293⟩,⟨Z1132,(R (R Z5021 u39 39) u103 103),Z1132,Z1132⟩,⟨Z1811,Z5645,Z1811,Z1811⟩,⟨(R u124 Z2662 124),Z6500,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z499,Z4051,(R (R Z7751 u44 44) u108 108),Z499⟩,⟨(R u84 Z1245 84),(R (R Z5168 u39 39) u103 103),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z1974,Z5782,Z1974,Z1974⟩,⟨Z2852,Z6746,Z2852,Z2852⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4363,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1439 u20 20) u60 60),Z5281,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u45 Z2299 45),Z6008,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3051,Z6984,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3465,Z7335,(R u1 Z100 1)⟩,⟨(R u84 Z1019 84),Z4907,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u93 Z1591 93),Z5538,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2526 49),Z6368,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3759,Z7641,(R (R Z350 u72 72) u103 103)⟩,⟨Z1149,Z5056,Z1149,Z1149⟩,⟨Z1837,(R (R Z5680 u39 39) u103 103),Z1837,Z1837⟩,⟨Z2736,Z6556,Z2736,Z2736⟩⟩,⟨⟨Z525,Z4142,(R (R Z7797 u44 44) u108 108),Z525⟩,⟨Z1322,Z5208,Z1322,Z1322⟩,⟨(R (R Z2078 u72 72) u103 103),Z5806,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u128 Z2880 128),Z6831,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨Z724,Z4434,Z724,Z724⟩,⟨(R u84 Z1456 84),Z5303,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2323 109),Z6062,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7019 u44 44) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨Z141,Z3533,(R (R Z7377 u44 44) u108 108),Z141⟩,⟨(R u84 Z1036 84),Z4933,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5573,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2574,Z6418,Z2574,Z2574⟩⟩,⟨⟨(R u8 Z369 8),Z3818,(R (R Z7669 u44 44) u108 108),(R u8 Z369 8)⟩,⟨Z1184,Z5098,Z1184,Z1184⟩,⟨(R u109 Z1905 109),Z5719,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2780,(R (R Z6604 u44 44) u108 108),Z2780,Z2780⟩⟩,⟨⟨Z551,Z4194,(R (R Z7828 u44 44) u108 108),Z551⟩,⟨Z1356,Z5230,Z1356,Z1356⟩,⟨(R Z2158 u44 44),(R (R Z5834 u39 39) u103 103),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2953,(R (R Z6867 u44 44) u108 108),Z2953,Z2953⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4506,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u93 Z1490 93),Z5436,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2358 109),Z6114,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3237,Z7113,Z3237,Z3237⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u128 (R u124 Z3291 124) 128),(R (R Z7121 u44 44) u108 108),(R u1 Z11 1)⟩,⟨(R u16 (R u8 Z791 8) 16),(R (R Z4523 u39 39) u103 103),(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u93 Z1495 93),Z5442,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2363 109),Z6124,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u84 Z177 84),Z3564,Z7504,(R u84 Z177 84)⟩,⟨(R u84 Z1041 84),(R (R Z4958 u39 39) u103 103),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5582,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2579 49),Z6432,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z376 8),Z3826,Z7678,(R u8 Z376 8)⟩,⟨Z1194,Z5111,Z1194,Z1194⟩,⟨Z1930,(R (R Z5725 u39 39) u103 103),Z1930,Z1930⟩,⟨Z2785,Z6624,Z2785,Z2785⟩⟩,⟨⟨Z560,Z4218,Z560,Z560⟩,⟨Z1368,Z5238,Z1368,Z1368⟩,⟨Z2172,Z5846,Z2172,Z2172⟩,⟨(R u124 Z2973 124),Z6891,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u128 Z3310 128),Z7177,(R u65 Z34 65)⟩,⟨(R Z905 u20 20),Z4615,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1527 93),Z5476,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6186,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨(R u8 Z261 8),Z3620,Z7573,(R u8 Z261 8)⟩,⟨Z1108,Z4998,Z1108,Z1108⟩,⟨Z1760,Z5621,Z1760,Z1760⟩,⟨(R u113 Z2617 113),Z6472,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z480,Z3876,Z7723,Z480⟩,⟨(R u8 Z1217 8),Z5146,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z1961,Z5749,Z1961,Z1961⟩,⟨(R Z2836 u103 103),Z6692,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z593,Z4318,Z593,Z593⟩,⟨Z1409,Z5261,Z1409,Z1409⟩,⟨Z2231,Z5980,Z2231,Z2231⟩,⟨(R Z3021 u60 60),(R (R Z6964 u44 44) u108 108),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3392,Z7267,(R u65 Z67 65)⟩,⟨(R u84 Z967 84),Z4667,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u29 Z1564 29),Z5516,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2515 113),Z6272,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z298,Z3708,(R (R Z7612 u44 44) u108 108),Z298⟩,⟨Z1138,(R (R Z5031 u39 39) u103 103),Z1138,Z1138⟩,⟨(R Z1817 u103 103),(R (R Z5655 u39 39) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u84 Z2673 84),Z6528,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z504,(R (R Z4091 u39 39) u103 103),(R (R Z7769 u44 44) u108 108),Z504⟩,⟨(R u93 Z1286 93),Z5174,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2042,(R (R Z5790 u39 39) u103 103),Z2042,Z2042⟩,⟨(R Z2865 u64 64),Z6768,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4384,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1445,(R (R Z5287 u39 39) u103 103),Z1445,Z1445⟩,⟨(R u45 Z2312 45),Z6024,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u128 (R u124 Z3085 124) 128),Z6996,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3495,Z7349,(R u65 Z115 65)⟩,⟨(R u84 Z1024 84),(R (R Z4913 u39 39) u103 103),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1604,Z5550,Z1604,Z1604⟩,⟨(R u49 Z2532 49),Z6384,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z356 8),Z3767,(R (R Z7653 u44 44) u108 108),(R u8 Z356 8)⟩,⟨Z1161,Z5066,Z1161,Z1161⟩,⟨Z1854,(R (R Z5686 u39 39) u103 103),Z1854,Z1854⟩,⟨Z2754,(R (R Z6574 u44 44) u108 108),Z2754,Z2754⟩⟩,⟨⟨Z536,(R (R Z4158 u39 39) u103 103),Z7803,Z536⟩,⟨Z1336,Z5215,Z1336,Z1336⟩,⟨Z2083,(R (R Z5819 u39 39) u103 103),Z2083,Z2083⟩,⟨(R u128 Z2886 128),Z6843,(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨(R Z771 u80 80),Z4451,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1470 29),Z5312,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2329,(R (R Z6074 u44 44) u108 108),Z2329,Z2329⟩,⟨(R Z3182 u64 64),Z7083,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u128 (R u124 Z3297 124) 128),(R (R Z7138 u44 44) u108 108),(R u65 Z20 65)⟩,⟨(R u16 (R u8 Z795 8) 16),Z4534,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u93 Z1499 93),Z5455,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2383 45),Z6134,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u84 Z187 84),Z3581,Z7522,(R u84 Z187 84)⟩,⟨(R u29 Z1057 29),Z4966,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1725,Z5593,Z1725,Z1725⟩,⟨(R u49 Z2589 49),Z6444,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3843,(R (R Z7690 u44 44) u108 108),(R u65 Z440 65)⟩,⟨Z1198,(R (R Z5119 u39 39) u103 103),Z1198,Z1198⟩,⟨Z1943,(R (R Z5730 u39 39) u103 103),Z1943,Z1943⟩,⟨Z2791,(R (R Z6636 u44 44) u108 108),Z2791,Z2791⟩⟩,⟨⟨Z564,Z4227,Z564,Z564⟩,⟨Z1378,Z5246,Z1378,Z1378⟩,⟨Z2182,Z5865,Z2182,Z2182⟩,⟨(R u124 Z2984 124),Z6896,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3320,Z7215,(R u1 Z38 1)⟩,⟨(R u84 Z921 84),(R (R Z4627 u39 39) u103 103),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1531 93),(R (R Z5486 u39 39) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2490 49),(R (R Z6206 u44 44) u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z272,Z3641,Z7588,Z272⟩,⟨Z1117,(R (R Z5004 u39 39) u103 103),Z1117,Z1117⟩,⟨Z1765,(R (R Z5627 u39 39) u103 103),Z1765,Z1765⟩,⟨Z2640,Z6477,Z2640,Z2640⟩⟩,⟨⟨Z488,Z3880,(R (R Z7741 u44 44) u108 108),Z488⟩,⟨Z1229,Z5159,Z1229,Z1229⟩,⟨Z1966,(R (R Z5764 u39 39) u103 103),Z1966,Z1966⟩,⟨Z2840,Z6723,Z2840,Z2840⟩⟩,⟨⟨(R Z612 u80 80),Z4336,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1414,Z5267,Z1414,Z1414⟩,⟨(R Z2237 u108 108),Z5990,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z3029 124),Z6974,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3417,(R (R Z7275 u44 44) u108 108),(R u65 Z71 65)⟩,⟨(R u84 Z971 84),Z4702,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u29 Z1568 29),Z5527,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2519 113),Z6288,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3719,(R (R Z7616 u44 44) u108 108),(R u8 Z308 8)⟩,⟨Z1142,Z5037,Z1142,Z1142⟩,⟨Z1822,Z5661,Z1822,Z1822⟩,⟨(R u113 Z2708 113),(R (R Z6542 u44 44) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z509,Z4122,(R (R Z7777 u44 44) u108 108),Z509⟩,⟨(R u93 Z1299 93),Z5179,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u8 Z2046 8),(R (R Z5795 u39 39) u103 103),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2869,(R (R Z6799 u44 44) u108 108),Z2869,Z2869⟩⟩,⟨⟨Z696,Z4401,Z696,Z696⟩,⟨(R u124 Z1449 124),Z5293,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2316 109),Z6046,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R (R Z7009 u44 44) u108 108),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3501,(R (R Z7363 u44 44) u108 108),(R u65 Z125 65)⟩,⟨(R u84 Z1028 84),Z4920,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u128 Z1639 128),(R (R Z5560 u39 39) u103 103),(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u113 Z2552 113),Z6396,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3794,(R (R Z7660 u44 44) u108 108),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1172,Z5071,Z1172,Z1172⟩,⟨Z1863,Z5701,Z1863,Z1863⟩,⟨Z2769,Z6584,Z2769,Z2769⟩⟩,⟨⟨Z543,Z4170,(R (R Z7818 u44 44) u108 108),Z543⟩,⟨Z1347,Z5220,Z1347,Z1347⟩,⟨(R u109 Z2116 109),(R (R Z5824 u39 39) u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2927 113),Z6859,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z776,Z4466,Z776,Z776⟩,⟨(R u29 Z1483 29),Z5426,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2333 45),Z6082,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u128 Z3199 128),Z7099,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u128 (R u124 Z3301 124) 128),Z7148,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4559 u39 39) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1503 29),Z5460,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2398 45),(R (R Z6144 u44 44) u108 108),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3591,(R (R Z7546 u44 44) u108 108),(R u65 Z221 65)⟩,⟨(R u93 Z1082 93),Z4978,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1737,Z5602,Z1737,Z1737⟩,⟨(R u113 Z2603 113),Z6456,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3855,Z7700,(R u65 Z452 65)⟩,⟨Z1203,Z5133,Z1203,Z1203⟩,⟨Z1948,Z5736,Z1948,Z1948⟩,⟨(R Z2810 u39 39),Z6654,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z568,Z4238,Z568,Z568⟩,⟨Z1389,Z5251,Z1389,Z1389⟩,⟨(R Z2186 u108 108),Z5942,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z2988 124),(R (R Z6925 u44 44) u108 108),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3335,Z7233,(R u1 Z43 1)⟩,⟨Z926,(R (R Z4634 u39 39) u103 103),Z926,Z926⟩,⟨(R u93 Z1535 93),Z5494,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2507 113),Z6228,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z290,Z3651,Z7597,Z290⟩,⟨Z1122,Z5010,Z1122,Z1122⟩,⟨Z1789,Z5633,Z1789,Z1789⟩,⟨(R (R Z2652 u20 20) u60 60),Z6484,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z496,Z3884,(R (R Z7748 u44 44) u108 108),Z496⟩,⟨(R u84 Z1238 84),(R (R Z5165 u39 39) u103 103),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1971,Z5774,Z1971,Z1971⟩,⟨Z2846,(R (R Z6741 u44 44) u108 108),Z2846,Z2846⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4354,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R (R Z1435 u20 20) u60 60),Z5278,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨Z2241,Z6000,Z2241,Z2241⟩,⟨(R u124 Z3033 124),Z6978,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3460,Z7323,(R u1 Z90 1)⟩,⟨(R u84 Z1016 84),Z4730,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u93 Z1582 93),Z5535,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2523 49),Z6358,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3739,Z7638,(R Z347 u72 72)⟩,⟨Z1146,Z5049,Z1146,Z1146⟩,⟨Z1830,Z5668,Z1830,Z1830⟩,⟨(R u113 Z2720 113),Z6550,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z516,Z4134,Z7782,Z516⟩,⟨Z1311,Z5185,Z1311,Z1311⟩,⟨Z2067,Z5800,Z2067,Z2067⟩,⟨Z2876,(R (R Z6822 u44 44) u108 108),Z2876,Z2876⟩⟩,⟨⟨(R Z720 u80 80),Z4414,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u84 Z1453 84),Z5298,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2320 109),Z6054,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7016 u44 44) u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3527,(R (R Z7370 u44 44) u108 108),(R u65 Z129 65)⟩,⟨(R u84 Z1032 84),Z4928,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R Z1653 u80 80),Z5567,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2556 113),Z6410,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u8 Z365 8),Z3800,Z7665,(R u8 Z365 8)⟩,⟨Z1181,(R (R Z5094 u39 39) u103 103),Z1181,Z1181⟩,⟨(R Z1869 u108 108),Z5716,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2776,Z6596,Z2776,Z2776⟩⟩,⟨⟨Z547,Z4183,(R (R Z7823 u44 44) u108 108),Z547⟩,⟨Z1353,(R (R Z5227 u39 39) u103 103),Z1353,Z1353⟩,⟨Z2136,(R (R Z5830 u39 39) u103 103),Z2136,Z2136⟩,⟨(R u113 Z2939 113),(R (R Z6864 u44 44) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R (R Z4483 u39 39) u103 103),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u93 Z1487 93),Z5433,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2339 45),Z6092,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3233 u64 64),Z7110,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u128 Z3305 128),(R (R Z7153 u44 44) u108 108),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4591 u39 39) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1507 29),Z5472,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2420 109),Z6164,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3614,(R (R Z7550 u44 44) u108 108),(R u65 Z233 65)⟩,⟨Z1095,Z4986,Z1095,Z1095⟩,⟨Z1753,Z5607,Z1753,Z1753⟩,⟨(R u113 Z2613 113),Z6464,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z471,Z3868,Z7708,Z471⟩,⟨Z1210,(R (R Z5140 u39 39) u103 103),Z1210,Z1210⟩,⟨Z1954,Z5743,Z1954,Z1954⟩,⟨Z2828,Z6668,Z2828,Z2828⟩⟩,⟨⟨(R u16 Z576 16),Z4250,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1403,Z5257,Z1403,Z1403⟩,⟨(R Z2211 u44 44),Z5960,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3011,Z6954,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3357,Z7243,(R u65 Z63 65)⟩,⟨Z953,(R (R Z4646 u39 39) u103 103),Z953,Z953⟩,⟨(R u29 Z1554 29),Z5501,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2511 113),Z6256,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3674,Z7601,(R Z294 u72 72)⟩,⟨Z1133,Z5022,Z1133,Z1133⟩,⟨(R Z1812 u103 103),Z5646,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6504,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z500,Z4054,(R (R Z7752 u44 44) u108 108),Z500⟩,⟨(R Z1251 u72 72),(R (R Z5170 u39 39) u103 103),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1975,Z5784,Z1975,Z1975⟩,⟨Z2853,Z6753,Z2853,Z2853⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4364,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1440,Z5283,Z1440,Z1440⟩,⟨(R u45 Z2301 45),Z6010,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u128 (R u124 Z3079 124) 128),(R (R Z6985 u44 44) u108 108),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3488,(R (R Z7336 u44 44) u108 108),(R u1 Z101 1)⟩,⟨(R u84 Z1020 84),Z4908,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u93 Z1592 93),Z5540,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2528 49),(R (R Z6374 u44 44) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3761,Z7644,(R (R Z351 u72 72) u103 103)⟩,⟨Z1152,Z5058,Z1152,Z1152⟩,⟨Z1845,(R (R Z5681 u39 39) u103 103),Z1845,Z1845⟩,⟨Z2743,Z6560,Z2743,Z2743⟩⟩,⟨⟨Z530,Z4143,(R (R Z7798 u44 44) u108 108),Z530⟩,⟨Z1323,Z5210,Z1323,Z1323⟩,⟨(R (R Z2079 u72 72) u103 103),Z5807,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u128 Z2881 128),(R (R Z6832 u44 44) u108 108),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R u16 Z729 16),Z4435,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5305,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u109 Z2324 109),Z6066,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3158,(R (R Z7020 u44 44) u108 108),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3536,(R (R Z7378 u44 44) u108 108),(R u8 Z159 8)⟩,⟨(R u84 Z1037 84),Z4935,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5576,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2575,Z6420,Z2575,Z2575⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3820,(R (R Z7670 u44 44) u108 108),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1186,Z5100,Z1186,Z1186⟩,⟨(R u109 Z1906 109),Z5720,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2781,Z6612,Z2781,Z2781⟩⟩,⟨⟨Z555,Z4198,Z7833,Z555⟩,⟨Z1357,Z5231,Z1357,Z1357⟩,⟨(R Z2159 u44 44),(R (R Z5837 u39 39) u103 103),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2964,Z6869,Z2964,Z2964⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4510,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u93 Z1491 93),Z5437,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2359 109),Z6116,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u128 Z3242 128),Z7114,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30782 ok30782)
