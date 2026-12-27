import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s34130 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359023) (lf 972886377069330440) (lf 57349)) (node (lf 134702322573461) (lf 95668115193886) (lf 1044942872669454404) (lf 134702322573461)) (node (lf 121510599237781) (lf 9372062974519473537064) (lf 121510599237781) (lf 121510599237781)) (node (lf 139104127590605) (lf 107756703145992) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12013723795) (lf 3342691) (lf 130849266335756) (lf 12013723795)) (node (lf 1564851) (lf 109963377180726) (lf 1153056760912593012) (lf 1564851)) (node (lf 136903762026697) (lf 9150449847353957941294) (lf 136903762026697) (lf 136903762026697)) (node (lf 68727597867061) (lf 1130534358286712852) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 29140078370853) (lf 13691543628) (lf 6125057704176870785044) (lf 29140078370853)) (node (lf 97926681115941660810297348) (lf 7084324430306089467934) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101321433) (lf 9372062981116543303732) (lf 15101321433) (lf 15101321433)) (node (lf 66528440393833) (lf 108862053679174) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 11068532865973856059428) (lf 819754099167117364) (lf 8560036937906308562980) (lf 11068532865973856059428)) (node (lf 59928820162573) (lf 8855211866882985787432) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638257831) (lf 9150539933640156676168) (lf 15638257831) (lf 15638257831)) (node (lf 141304359002305) (lf 108856348868616) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 1098997064119549960) (lf 7158066364012550996100)) (node (lf 65424633159703) (lf 100066832859176) (lf 8560262136579375169606) (lf 65424633159703)) (node (lf 65426781003847) (lf 9150404810258172526636) (lf 65426781003847) (lf 65426781003847)) (node (lf 8523735087) (lf 138004682096648) (lf 8523735087) (lf 8523735087))) (node (node (lf 5838921751) (lf 3228021) (lf 972859988789870606) (lf 5838921751)) (node (lf 8389107757) (lf 138551351017536) (lf 8389107757) (lf 8389107757)) (node (lf 1810635) (lf 9298113871936450363438) (lf 1810635) (lf 1810635)) (node (lf 136905641205973) (lf 1130534358420930582) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1368103) (lf 16912769148) (lf 8707745989688981749780) (lf 1368103)) (node (lf 127008023060679) (lf 8855247890182446678046) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990885) (lf 7896125297933001785398) (lf 1990885) (lf 1990885)) (node (lf 141303956283625) (lf 127553751547984) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 11142112669538808283150) (lf 954868679756505152) (lf 1044925280483409956) (lf 11142112669538808283150)) (node (lf 6376005647) (lf 9150395800859894513704) (lf 6376005647) (lf 6376005647)) (node (lf 108807751488355205487820872) (lf 8855401037858544992332) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 9482770506747171700960) (lf 747678904554258440) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 1105927) (lf 3408207) (lf 91262015356940) (lf 1105927)) (node (lf 4362526761) (lf 112161729380396) (lf 1071984262045827152) (lf 4362526761)) (node (lf 9076798002144061571222) (lf 9150503889449974857772) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 62129856946257) (lf 129752774836236) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5972877333) (lf 3441021) (lf 1044926379994693646) (lf 5972877333)) (node (lf 8523341871) (lf 123159530176596) (lf 8523341871) (lf 8523341871)) (node (lf 8389402717) (lf 9150404814656219037748) (lf 8389402717) (lf 8389402717)) (node (lf 69827109511255) (lf 1130534359360454692) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 6715398561535624495238) (lf 1080953531370700830) (lf 9076870022348193775636) (lf 6715398561535624495238)) (node (lf 44535120453641) (lf 8855301933377975222302) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047258149) (lf 9372080996614564446262) (lf 7047258149) (lf 7047258149)) (node (lf 2056427) (lf 1130537661385048152) (lf 2056427) (lf 2056427))) (node (node (lf 16174817455) (lf 1144024264971190339) (lf 1153055656032239652) (lf 16174817455)) (node (lf 62128917192781) (lf 9150449844055423057960) (lf 62128917192781) (lf 62128917192781)) (node (lf 9150666052579048063176) (lf 9371954912317672259668) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3383707) (lf 1071939182068416520) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9740205152082650513412) (lf 3391835) (lf 882795691481792524) (lf 9740205152082650513412)) (node (lf 11511308769138041061416) (lf 131953073193006) (lf 9076897081329353392216) (lf 11511308769138041061416)) (node (lf 6510288981) (lf 7084360467899201519662) (lf 6510288981) (lf 6510288981)) (node (lf 17248952553) (lf 130852286480398) (lf 17248952553) (lf 17248952553))) (node (node (lf 10551960982613777399822) (lf 13087637548) (lf 130849266335758) (lf 10551960982613777399822)) (node (lf 17248559293) (lf 139654083887216) (lf 17248559293) (lf 17248559293)) (node (lf 6376054815) (lf 9371846808334429126708) (lf 6376054815) (lf 6376054815)) (node (lf 136905775440055) (lf 140754334040102) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 11342766245) (lf 1080971124227833896) (lf 1062931982679932950) (lf 11342766245)) (node (lf 119310502125765) (lf 8855392005370522796062) (lf 119310502125765) (lf 119310502125765)) (node (lf 15369543845) (lf 8855392024062220468288) (lf 15369543845) (lf 15369543845)) (node (lf 14093884496544902529086) (lf 1130537662727225452) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12282405043) (lf 1008923975214694486) (lf 8781623047872106397734) (lf 12282405043)) (node (lf 64327403610181) (lf 9371864816135868874792) (lf 64327403610181) (lf 64327403610181)) (node (lf 68726792478765) (lf 9372081028500401651824) (lf 68726792478765) (lf 68726792478765)) (node (lf 3490079) (lf 91264834125832) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1106053) (lf 3424567) (lf 1098987168514752520) (lf 1106053)) (node (lf 134702322458773) (lf 109961766567966) (lf 8560262135479863541828) (lf 134702322458773)) (node (lf 134705007206597) (lf 7822203208151649861676) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298240007368016167116) (lf 108862053597192) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5704687637) (lf 3309929) (lf 140751984590860) (lf 5704687637)) (node (lf 1466539) (lf 123157516910646) (lf 1466539) (lf 1466539)) (node (lf 1117012018962530504) (lf 7896107279136445759534) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 112434676557187077582258228) (lf 140747891441684) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 88255274378863047984037892) (lf 14228676692) (lf 7969732111551181389844) (lf 88255274378863047984037892)) (node (lf 112713432342661) (lf 9297933719155262193694) (lf 112713432342661) (lf 112713432342661)) (node (lf 17248821469) (lf 7822284278442500816950) (lf 17248821469) (lf 17248821469)) (node (lf 8121147497) (lf 1130531063107223622) (lf 8121147497) (lf 8121147497))) (node (node (lf 130303739125925) (lf 963877534721294388) (lf 7305793448880598712356) (lf 130303739125925)) (node (lf 130305886871749) (lf 7379481348182792060968) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577781959) (lf 9298122893429356281928) (lf 16577781959) (lf 16577781959)) (node (lf 141304358904033) (lf 90162369511432) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 2483101701) (lf 3293509) (lf 1071984262045827080) (lf 2483101701)) (node (lf 105015642742935) (lf 116559507521576) (lf 8781695123058330501190) (lf 105015642742935)) (node (lf 103367511432038939215151126) (lf 7822284272944942678060) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507192058031) (lf 138005219033096) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118209782145171) (lf 3162487) (lf 882795691481792526) (lf 118209782145171)) (node (lf 16980091061) (lf 123158724870216) (lf 16980091061) (lf 16980091061)) (node (lf 1827019) (lf 8855446057362144362542) (lf 1827019) (lf 1827019)) (node (lf 139104664461493) (lf 140754333909014) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 88858040197222780681601030) (lf 17046683715) (lf 1153030366190682132) (lf 88858040197222780681601030)) (node (lf 1035945575462789314) (lf 7084369466302363254814) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1990887) (lf 9150539923744552026166) (lf 1990887) (lf 1990887)) (node (lf 9445854497302812360920) (lf 130852286480464) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 11142328850567594819598) (lf 1080969474624847936) (lf 1107975676206120996) (lf 11142328850567594819598)) (node (lf 7449665551) (lf 7379517376979811090472) (lf 7449665551) (lf 7449665551)) (node (lf 108807751488355205487591464) (lf 9150666036628746534988) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 9482770504547611443392) (lf 972858889278226440) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 4764803079) (lf 3244369) (lf 127550328258572) (lf 4764803079)) (node (lf 8120623145) (lf 131952938975276) (lf 140753326932048) (lf 8120623145)) (node (lf 1777753) (lf 8265096202707324796972) (lf 1777753) (lf 1777753)) (node (lf 1657386792662171728) (lf 17181925388) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 172041) (lf 3383707) (lf 891820483057057806) (lf 172041)) (node (lf 12819292335) (lf 139652204838996) (lf 12819292335) (lf 12819292335)) (node (lf 15101305045) (lf 7896071253637961613364) (lf 15101305045) (lf 15101305045)) (node (lf 69826975260727) (lf 140754334023716) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 8486322024707295297670) (lf 1144003926154002462) (lf 1153012774138593302) (lf 8486322024707295297670)) (node (lf 48933703852101) (lf 8265042151815214858270) (lf 48933703852101) (lf 48933703852101)) (node (lf 7852564549) (lf 8265042170506912530496) (lf 7852564549) (lf 7852564549)) (node (lf 14020088513050675216444) (lf 140754334449752) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 16174653609) (lf 1080976073842098252) (lf 891803991053746214) (lf 16174653609)) (node (lf 5839167571) (lf 7896107275837910876200) (lf 5839167571) (lf 5839167571)) (node (lf 9150666052579047833768) (lf 9372062998708729348180) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3293449) (lf 882795691481792520) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1207006482449645572) (lf 3539291) (lf 1071946878649925644) (lf 1207006482449645572)) (node (lf 1007677) (lf 100067638165556) (lf 1153051262549065832) (lf 1007677)) (node (lf 6510288969) (lf 7379517380278345973806) (lf 6510288969) (lf 6510288969)) (node (lf 7852679251) (lf 17181138958) (lf 7852679251) (lf 7852679251))) (node (node (lf 999903581552459926) (lf 12080930868) (lf 1071975465952673806) (lf 999903581552459926)) (node (lf 614467) (lf 6420223629252828135454) (lf 614467) (lf 614467)) (node (lf 15101321431) (lf 8855392017465150701620) (lf 15101321431) (lf 15101321431)) (node (lf 135805995245751) (lf 138001863278660) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 127554691580068) (lf 1144006675268616232) (lf 8560262110191096102934) (lf 127554691580068)) (node (lf 1044953874296258756) (lf 8265105202209998159902) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7986815079) (lf 9371909865326282195008) (lf 7986815079) (lf 7986815079)) (node (lf 141304358953199) (lf 1130538762238869612) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 16308953267) (lf 1144031961552699459) (lf 8707908129171172032550) (lf 16308953267)) (node (lf 64327135043605) (lf 8265105207707556298792) (lf 64327135043605) (lf 64327135043605)) (node (lf 68726792233005) (lf 10401972232) (lf 68726792233005) (lf 68726792233005)) (node (lf 3227941) (lf 1071947978161569800) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138823) (lf 3440955) (lf 127550328799240) (lf 1138823)) (node (lf 1098977826827436180) (lf 123155906297886) (lf 9003074065242245660740) (lf 1098977826827436180)) (node (lf 8117540287063797563540) (lf 7084360466799689891884) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9298226494919463764140) (lf 118753161601032) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 116558232961156) (lf 3285391) (lf 140753461166092) (lf 116558232961156)) (node (lf 2056347) (lf 139650191573046) (lf 2056347) (lf 2056347)) (node (lf 761939) (lf 9371846805035894243374) (lf 761939) (lf 761939)) (node (lf 136905641320661) (lf 1130494776001740822) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 125905692598437) (lf 15033172035) (lf 7231871355800711905300) (lf 125905692598437)) (node (lf 8412670172896167502018) (lf 7527055295275178770462) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 942181) (lf 7527172402059630149686) (lf 942181) (lf 942181)) (node (lf 8121131097) (lf 1130534361642156102) (lf 8121131097) (lf 8121131097))) (node (node (lf 130304812884133) (lf 1144021519816441908) (lf 9002893903664964468772) (lf 130304812884133)) (node (lf 129756131049668) (lf 9150368779262130241576) (lf 129756131049668) (lf 129756131049668)) (node (lf 1908841) (lf 9150666034429723279432) (lf 1908841) (lf 1908841)) (node (lf 141304224751841) (lf 5368823816) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 4630618117) (lf 3260743) (lf 140753326931976) (lf 4630618117)) (node (lf 1107989974220161190) (lf 136350717116456) (lf 1153051260267364422) (lf 1107989974220161190)) (node (lf 135804653084887) (lf 9371810775139363586092) (lf 135804653084887) (lf 135804653084887)) (node (lf 1144046262788374758) (lf 90170355646476) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 118209782145159) (lf 3309943) (lf 1044925280483049486) (lf 118209782145159)) (node (lf 4362592311) (lf 139651399532616) (lf 4362592311) (lf 4362592311)) (node (lf 2056403) (lf 9372026949020989390894) (lf 2056403) (lf 2056403)) (node (lf 9298276040563618513076) (lf 891802896575283236) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 88859811120685952352403462) (lf 783715955963707422) (lf 1107966880113098772) (lf 88859811120685952352403462)) (node (lf 1035945575395639430) (lf 8264961087021922041886) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925315) (lf 9371909859828724056118) (lf 1925315) (lf 1925315)) (node (lf 1153058410315186392) (lf 17180524571) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 16040452263) (lf 918844280247222339) (lf 9002983975657512042532) (lf 16040452263)) (node (lf 5436448841) (lf 8855256902879259574312) (lf 5436448841) (lf 5436448841)) (node (lf 136904835915977) (lf 9372081008709192351820) (lf 136904835915977) (lf 136904835915977)) (node (lf 3219847) (lf 1098959680723648520) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617434119) (lf 3424597) (lf 738671705165299724) (lf 2617434119)) (node (lf 8120705077) (lf 98967723868206) (lf 9003056061838852423768) (lf 8120705077)) (node (lf 5973401685) (lf 9150548925446248644652) (lf 5973401685) (lf 5973401685)) (node (lf 141303419363565) (lf 108862053597198) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1261056275651919880) (lf 3506559) (lf 972886377069330446) (lf 1261056275651919880)) (node (lf 17114325167) (lf 138552827412566) (lf 17114325167) (lf 17114325167)) (node (lf 16980353237) (lf 9371810779537410097204) (lf 16980353237) (lf 16980353237)) (node (lf 113038991888536552793096246) (lf 1130522264866586662) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 57727112241189) (lf 864783498371137576) (lf 1153029266813255702) (lf 57727112241189)) (node (lf 48933166948361) (lf 9371846796239801221150) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443580645) (lf 9371846814931498893376) (lf 16443580645) (lf 16443580645)) (node (lf 139104664527037) (lf 1130534363923857512) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1581225) (lf 1144026466477916236) (lf 9076689888258703278118) (lf 1581225)) (node (lf 16309215443) (lf 9298059825442386935848) (lf 16309215443) (lf 16309215443)) (node (lf 16040960235) (lf 9150666042126304673878) (lf 16040960235) (lf 16040960235)) (node (lf 3211535) (lf 1044925280483049480) (lf 3211535) (lf 3211535)))) (node (node (node (lf 3154239495) (lf 3440993) (lf 972885277557686284) (lf 3154239495)) (node (lf 1007679) (lf 116560312827956) (lf 1153056760107286632) (lf 1007679)) (node (lf 123709622509781) (lf 9150404811357684154414) (lf 123709622509781) (lf 123709622509781)) (node (lf 16443662515) (lf 1130494775867523092) (lf 16443662515) (lf 16443662515))) (node (node (lf 15033958558) (lf 12214362166) (lf 140753058463758) (lf 15033958558)) (node (lf 1663171) (lf 7527028273677414498334) (lf 1663171) (lf 1663171)) (node (lf 17114587295) (lf 8855401024664405458996) (lf 17114587295) (lf 17114587295)) (node (lf 135805189939383) (lf 1062957274601717828) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 11745468587) (lf 1080971124496269356) (lf 1153049058022850582) (lf 11745468587)) (node (lf 127557845983430) (lf 9298275992726942973982) (lf 127557845983430) (lf 127557845983430)) (node (lf 7449927751) (lf 9150666030031676768320) (lf 7449927751) (lf 7449927751)) (node (lf 9445881521099734106334) (lf 140753461534830) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 7852171315) (lf 1135039060579942512) (lf 1153051258119880742) (lf 7852171315)) (node (lf 102762974708232082422267924) (lf 8855446054063609479208) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 139104127639757) (lf 85222083428360) (lf 139104127639757) (lf 139104127639757)) (node (lf 3162407) (lf 891820483057057800) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204363) (lf 3473729) (lf 17180524552) (lf 1204363)) (node (lf 3691307031) (lf 139648580960286) (lf 1044943972181082182) (lf 3691307031)) (node (lf 1761367) (lf 9297969755648862617644) (lf 1761367) (lf 1761367)) (node (lf 69826572574767) (lf 138004279394312) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 116560313360516) (lf 3482023) (lf 1044916484389896206) (lf 116560313360516)) (node (lf 4362575917) (lf 117660629778496) (lf 4362575917) (lf 4362575917)) (node (lf 778267) (lf 9298077843139431333934) (lf 778267) (lf 778267)) (node (lf 134706483601589) (lf 1130522263792844822) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 8412526040113757855906) (lf 16107724912) (lf 9076545763175022510100) (lf 8412526040113757855906)) (node (lf 8412670172895966150788) (lf 9371729702649489375262) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 942147) (lf 8855337975369133785142) (lf 942147) (lf 942147)) (node (lf 136905775554777) (lf 140750776918086) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 61026049810471) (lf 1116999922186387510) (lf 8781541981979301953572) (lf 61026049810471)) (node (lf 5436432455) (lf 7379508369780556333096) (lf 5436432455) (lf 5436432455)) (node (lf 66528037642313) (lf 9372081006510169096264) (lf 66528037642313) (lf 66528037642313)) (node (lf 141304224555201) (lf 134148203331592) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 11074183301) (lf 3391821) (lf 1108019656671526920) (lf 11074183301)) (node (lf 9076653868811560468630) (lf 98967589650476) (lf 1062968266563715152) (lf 9076653868811560468630)) (node (lf 135804116164759) (lf 8265042159511796252716) (lf 135804116164759) (lf 135804116164759)) (node (lf 1144046262788341934) (lf 16844980236) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 963870385950048390) (lf 3219847) (lf 882796790993436686) (lf 963870385950048390)) (node (lf 4228309039) (lf 131955086458956) (lf 4228309039) (lf 4228309039)) (node (lf 9224371956932425629850) (lf 7084369478396991160372) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9298276040562678857908) (lf 1130522264732368932) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 127005875314855) (lf 918841536971112478) (lf 1153040261795479572) (lf 127005875314855)) (node (lf 57729259987013) (lf 9371765731446508404766) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876069) (lf 9150666024534118629430) (lf 1876069) (lf 1876069)) (node (lf 1040507) (lf 1130531064315183192) (lf 1040507) (lf 1040507))) (node (node (lf 1433773) (lf 963880277192015939) (lf 1153049058962374692) (lf 1433773)) (node (lf 7583965257) (lf 7822284270745919422504) (lf 7583965257) (lf 7583965257)) (node (lf 136904835899561) (lf 9298122900026426048596) (lf 136904835899561) (lf 136904835899561)) (node (lf 3416479) (lf 891795194289242120) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13355901063) (lf 3490135) (lf 81369229328396) (lf 13355901063)) (node (lf 532521) (lf 112161863598126) (lf 9076861052532334362712) (lf 532521)) (node (lf 5973401673) (lf 9150666019036560490540) (lf 5973401673) (lf 5973401673)) (node (lf 17248952559) (lf 138003205521422) (lf 17248952559) (lf 17248952559))) (node (node (lf 1269899) (lf 11274838056) (lf 140750776483854) (lf 1269899)) (node (lf 175926223028284) (lf 138553498501216) (lf 175926223028284) (lf 175926223028284)) (node (lf 8523620447) (lf 8265042163909842763828) (lf 8523620447) (lf 8523620447)) (node (lf 140204444672231) (lf 1130533259983028262) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 2751766537) (lf 918841537642201128) (lf 8781541974282720559126) (lf 2751766537)) (node (lf 57729796874249) (lf 9150503881753393463326) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676933) (lf 9150503900445091135552) (lf 15906676933) (lf 15906676933)) (node (lf 9445872513899808129212) (lf 140754334580840) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1080969475363537064) (lf 1080980466318344259) (lf 1071947978161913894) (lf 1080969475363537064)) (node (lf 48933972369477) (lf 8265060171711282511912) (lf 48933972369477) (lf 48933972369477)) (node (lf 16040943787) (lf 9298240000213807661152) (lf 16040943787) (lf 16040943787)) (node (lf 3359007) (lf 1107975676205760520) (lf 3359007) (lf 3359007)))) (node (node (node (lf 5570224147) (lf 3539297) (lf 1071965570347876364) (lf 5570224147)) (node (lf 1548467) (lf 136351522422836) (lf 1153055660864077932) (lf 1548467)) (node (lf 136904298930391) (lf 7822284274044454305838) (lf 136904298930391) (lf 136904298930391)) (node (lf 9224480056519836713138) (lf 1130522263658627092) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1368227) (lf 12885450816) (lf 7231799298206673846292) (lf 1368227)) (node (lf 46734143692805) (lf 9150341752166807830558) (lf 46734143692805) (lf 46734143692805)) (node (lf 1585320401457348696) (lf 9150593965840568942644) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9150697582724241866934) (lf 140750642249755) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 15772016811) (lf 954858784151855150) (lf 7231871364596804927524) (lf 15772016811)) (node (lf 13758980235) (lf 7527046293573482151976) (lf 13758980235) (lf 13758980235)) (node (lf 6912794663) (lf 7822338331533634011208) (lf 6912794663) (lf 6912794663)) (node (lf 9408965512754617893054) (lf 140754334695542) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 7852171285) (lf 1144050653250650179) (lf 8560181070686570725444) (lf 7852171285)) (node (lf 119311307530389) (lf 9150666016837537234984) (lf 119311307530389) (lf 119311307530389)) (node (lf 132507057823949) (lf 90170355646472) (lf 132507057823949) (lf 132507057823949)) (node (lf 3309863) (lf 1062957271447273480) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 90117) (lf 3457327) (lf 1044943972181000200) (lf 90117)) (node (lf 103915996881045) (lf 98966650126366) (lf 1062957271447371844) (lf 103915996881045)) (node (lf 134704738771141) (lf 6715398563727063498796) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104127590573) (lf 107762541953032) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14161207443) (lf 3178857) (lf 17180524556) (lf 14161207443)) (node (lf 1564843) (lf 112162400469046) (lf 1564843) (lf 1564843)) (node (lf 136904298930377) (lf 9371810776238875213870) (lf 136904298930377) (lf 136904298930377)) (node (lf 68727329169461) (lf 1130537656821645332) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 24741763391493) (lf 13690830915) (lf 7231862348601457147924) (lf 24741763391493)) (node (lf 97926681115943859833552900) (lf 7379472335485979164702) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 17248821471) (lf 9372080995515052818484) (lf 17248821471) (lf 17248821471)) (node (lf 66528440393817) (lf 138001997496390) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 11068532865973856059404) (lf 878307492533633076) (lf 8707610890496253411364) (lf 11068532865973856059404)) (node (lf 59928551661581) (lf 9150359772062875484200) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577847527) (lf 9371900862525073948744) (lf 16577847527) (lf 16577847527)) (node (lf 141304358969585) (lf 5368807432) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1089541) (lf 3195205) (lf 1108004263508508680) (lf 1089541)) (node (lf 93696104730988573316399126) (lf 105564391079976) (lf 8707836089169320017990) (lf 93696104730988573316399126)) (node (lf 65426780905495) (lf 9297978762848117375020) (lf 65426780905495) (lf 65426780905495)) (node (lf 140203907735787) (lf 134150821412872) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 47832447049751) (lf 3277173) (lf 1071939182068416526) (lf 47832447049751)) (node (lf 12953559221) (lf 139650862661696) (lf 12953559221) (lf 12953559221)) (node (lf 2056413) (lf 8855401021365870575662) (lf 2056413) (lf 2056413)) (node (lf 136905641205941) (lf 1130537656955863062) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 30239724216359) (lf 16912449603) (lf 1153029266679037972) (lf 30239724216359)) (node (lf 118210990497927) (lf 9150395795362336374814) (lf 118210990497927) (lf 118210990497927)) (node (lf 1876163) (lf 8265060179407863906358) (lf 1876163) (lf 1876163)) (node (lf 141303956283609) (lf 138004279394384) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 11142328850567594852390) (lf 963877535526600768) (lf 1062939679261327396) (lf 11142328850567594852390)) (node (lf 7449747471) (lf 9297969753449839362088) (lf 7449747471) (lf 7449747471)) (node (lf 108807751488355205487820840) (lf 9298122895628379537484) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 9482770506747171700928) (lf 882786895388639240) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 1006706695) (lf 3457359) (lf 108856348885004) (lf 1006706695)) (node (lf 532535) (lf 116559775957036) (lf 1099005860212703312) (lf 532535)) (node (lf 9076770979996205891734) (lf 9298077842039919706156) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 62129856913489) (lf 138004547862540) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 188425) (lf 3473789) (lf 1071947978161569806) (lf 188425)) (node (lf 8523341855) (lf 131955623329876) (lf 8523341855) (lf 8523341855)) (node (lf 6241820749) (lf 9297978767246163886132) (lf 6241820749) (lf 6241820749)) (node (lf 69827109511223) (lf 1130537657895387172) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 8486322024707362447522) (lf 1080950779504255006) (lf 738672807629848598) (lf 8486322024707362447522)) (node (lf 57730333745223) (lf 9150449838557864919070) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852630117) (lf 7527172407557188288576) (lf 7852630117) (lf 7852630117)) (node (lf 2072701) (lf 1130538760896692312) (lf 2072701) (lf 2072701))) (node (node (lf 1974447) (lf 954875276826345539) (lf 7305793449980110340134) (lf 1974447)) (node (lf 62128917192777) (lf 9371810772940340330536) (lf 62128917192777) (lf 62128917192777)) (node (lf 9150666052579048063144) (lf 9150666041026793046100) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3178761) (lf 1098960780235292680) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1006739467) (lf 3440987) (lf 891802890870751244) (lf 1006739467)) (node (lf 516157) (lf 136351119769646) (lf 1153055659521900632) (lf 516157)) (node (lf 5973385289) (lf 7527082325669036064814) (lf 5973385289) (lf 5973385289)) (node (lf 1153054011731837160) (lf 138004682096654) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 86441664369572064459407374) (lf 11678277678) (lf 135247849717774) (lf 86441664369572064459407374)) (node (lf 2105537) (lf 138555109113976) (lf 2105537) (lf 2105537)) (node (lf 1040479) (lf 7822338320538517733428) (lf 1040479) (lf 1040479)) (node (lf 136905775308983) (lf 891820488761327684) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 128104447402149) (lf 1116985077504344104) (lf 1071939182068891670) (lf 128104447402149)) (node (lf 128106595147973) (lf 9150539910550412492830) (lf 128106595147973) (lf 128106595147973)) (node (lf 9003074085041038983332) (lf 8265105220901695832128) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 14093884496544902398014) (lf 1108015258624950299) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12148170899) (lf 1117010368419266646) (lf 9002983976757023670310) (lf 12148170899)) (node (lf 48933972254741) (lf 8855392010868080934952) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727060930637) (lf 9372081032898448162936) (lf 68727060930637) (lf 68727060930637)) (node (lf 3522847) (lf 972868784883023880) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204357) (lf 3277113) (lf 1107994367903711240) (lf 1204357)) (node (lf 846776247694688404) (lf 112160789856286) (lf 8707836088069808390212) (lf 846776247694688404)) (node (lf 121510330671253) (lf 9150368781461153497132) (lf 121510330671253) (lf 121510330671253)) (node (lf 9298240007368016167084) (lf 138001997414408) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 117110136283283) (lf 3342697) (lf 1071984262045827084) (lf 117110136283283)) (node (lf 1466523) (lf 131953610063926) (lf 1466523) (lf 1466523)) (node (lf 1117015867454570696) (lf 8265042160611307880494) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 112434528969722038816768052) (lf 140747421474836) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 88255274414891845003001860) (lf 14362632278) (lf 8707601874500905631764) (lf 88255274414891845003001860)) (node (lf 125908377247941) (lf 6715398556030482104350) (lf 125908377247941) (lf 125908377247941)) (node (lf 17248821465) (lf 8265006136212335362102) (lf 17248821465) (lf 17248821465)) (node (lf 8121147481) (lf 1062958374113345606) (lf 8121147481) (lf 8121147481))) (node (node (lf 12684992677) (lf 1080962877555081268) (lf 882795692287361060) (lf 12684992677)) (node (lf 130306960629957) (lf 7895990182247599030312) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577781927) (lf 9371909869724328706120) (lf 16577781927) (lf 16577781927)) (node (lf 141304358904001) (lf 91262015356936) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 4630585349) (lf 3342661) (lf 1099005860212703240) (lf 4630585349)) (node (lf 135802505322647) (lf 117659019165736) (lf 9003056051943247773766) (lf 135802505322647)) (node (lf 103367511432038389123694614) (lf 7896071249239915102252) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140203907735727) (lf 17181138952) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 100615985488007) (lf 3211639) (lf 891802890870751246) (lf 100615985488007)) (node (lf 16980091053) (lf 131954818023496) (lf 16980091053) (lf 16980091053)) (node (lf 2056415) (lf 9298167915131978907694) (lf 2056415) (lf 2056415)) (node (lf 139104664330421) (lf 747687708499165220) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 88859811120685952419553314) (lf 17047249022) (lf 972858889278717972) (lf 88859811120685952419553314)) (node (lf 963880284776317062) (lf 7379517371482252951582) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1892547) (lf 9298113876334496874550) (lf 1892547) (lf 1892547)) (node (lf 1153058410315284712) (lf 138004682096720) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 11745452199) (lf 1080971125838446656) (lf 140748494864420) (lf 11745452199)) (node (lf 12322920488879407054918) (lf 7527091329569755938856) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 108807751488355205353373736) (lf 9298239989218691383372) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 9482761497348356702400) (lf 1044916484389896200) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1543626759) (lf 3293521) (lf 130849265795084) (lf 1543626759)) (node (lf 991287) (lf 136350985551916) (lf 140753461166160) (lf 991287)) (node (lf 53332287348821) (lf 8855392013067104190508) (lf 53332287348821) (lf 53332287348821)) (node (lf 1657386792662138960) (lf 137999715434510) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 5972860937) (lf 3408255) (lf 107757508788238) (lf 5972860937)) (node (lf 12819292319) (lf 123159664394326) (lf 12819292319) (lf 12819292319)) (node (lf 15101305037) (lf 8855301945472603127860) (lf 15101305037) (lf 15101305037)) (node (lf 65428660084791) (lf 1130511269750145062) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1384489) (lf 1144001175226966046) (lf 7969876227838769135638) (lf 1384489)) (node (lf 57729796874309) (lf 8855337962174994251806) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564517) (lf 8855337980866691924032) (lf 7852564517) (lf 7852564517)) (node (lf 14020088513050138345532) (lf 1062977065811017832) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1581229) (lf 1117004865827602499) (lf 8560181054193896308774) (lf 1581229)) (node (lf 14430150867) (lf 8265042157312772997160) (lf 14430150867) (lf 14430150867)) (node (lf 9150666052578913616040) (lf 9372081013107238862932) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3326217) (lf 891802890870751240) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9887797121270128132100) (lf 3318163) (lf 882796790993436684) (lf 9887797121270128132100)) (node (lf 516147) (lf 105565196386356) (lf 1153052362060709992) (lf 516147)) (node (lf 8120967257) (lf 7527091332868290822190) (lf 8120967257) (lf 8120967257)) (node (lf 7852679219) (lf 17181925390) (lf 7852679219) (lf 7852679219))) (node (node (lf 1581215) (lf 12080144436) (lf 140751984590862) (lf 1581215)) (node (lf 680003) (lf 6715371534432717832222) (lf 680003) (lf 680003)) (node (lf 17114603743) (lf 9150539922645040398388) (lf 17114603743) (lf 17114603743)) (node (lf 140204310323415) (lf 972885282054144068) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 3154485291) (lf 878307491996762156) (lf 8707836062781040951318) (lf 3154485291)) (node (lf 118760746303684) (lf 9150548917749667250206) (lf 118760746303684) (lf 118760746303684)) (node (lf 7047274567) (lf 8855446067257749012544) (lf 7047274567) (lf 7047274567)) (node (lf 141304358953151) (lf 140754334613612) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 16308920467) (lf 1144037461594194016) (lf 8781695105466144456742) (lf 16308920467)) (node (lf 102762974726248130400632900) (lf 8855401018067335692328) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 110016382146554406048989228) (lf 16844423176) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3260709) (lf 1098969576328445960) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 129749620490248) (lf 1204359)) (node (lf 9002857884217955877012) (lf 131951999451166) (lf 9076861041537218084932) (lf 9002857884217955877012)) (node (lf 9003002018649834406036) (lf 7379508371979579588652) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9298240007367613317292) (lf 118757658394632) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 116560313360530) (lf 3375473) (lf 738671705165299726) (lf 116560313360530)) (node (lf 9224227824150015983770) (lf 109964048269376) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 761931) (lf 7822338317239982850094) (lf 761931) (lf 761931)) (node (lf 136905641320629) (lf 1130511268676403222) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 125906229469349) (lf 15033983072) (lf 7305658332095684329492) (lf 125906229469349)) (node (lf 7822338331541218279556) (lf 8855220868584682405918) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 827459) (lf 7822320307239519846454) (lf 827459) (lf 827459)) (node (lf 8121032793) (lf 1130537660177088582) (lf 8121032793) (lf 8121032793))) (node (node (lf 1062952877763674276) (lf 878307492667850806) (lf 1153029267752779812) (lf 1062952877763674276)) (node (lf 129757137707210) (lf 9371729708147047514152) (lf 129757137707210) (lf 129757137707210)) (node (lf 62129454227529) (lf 9298239987019668127816) (lf 62129454227529) (lf 62129454227529)) (node (lf 141304224751809) (lf 118753161494536) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 2483200005) (lf 3293511) (lf 1099009158747635720) (lf 2483200005)) (node (lf 1107989974220161174) (lf 138549740404776) (lf 1153052359779008582) (lf 1107989974220161174)) (node (lf 135804250415303) (lf 7527172396562072010796) (lf 135804250415303) (lf 135804250415303)) (node (lf 9372026984762366017710) (lf 137999715434508) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 819742003734659206) (lf 3342711) (lf 1071946878649925646) (lf 819742003734659206)) (node (lf 4362592303) (lf 116561923440716) (lf 4362592303) (lf 4362592303)) (node (lf 1728667) (lf 9298276001523035996206) (lf 1728667) (lf 1728667)) (node (lf 9298276040563618382004) (lf 1130512369127571492) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 100617059377319) (lf 783713201077731358) (lf 140747421122580) (lf 100617059377319)) (node (lf 1646665) (lf 8855256897381701435422) (lf 1646665) (lf 1646665)) (node (lf 1925283) (lf 9150593966940080570422) (lf 1925283) (lf 1925283)) (node (lf 1153058410180968664) (lf 17181139024) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 16040583343) (lf 918844288233209928) (lf 1153040262869221412) (lf 16040583343)) (node (lf 6510223437) (lf 9150404808059149271080) (lf 6510223437) (lf 6510223437)) (node (lf 136904835915945) (lf 8265105231896812109908) (lf 136904835915945) (lf 136904835915945)) (node (lf 3293443) (lf 1107966880112607240) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764917767) (lf 3359063) (lf 747678904554258444) (lf 4764917767)) (node (lf 434217) (lf 100067235512366) (lf 9076843038133824847960) (lf 434217)) (node (lf 53332287348809) (lf 9298122878036193493036) (lf 53332287348809) (lf 53332287348809)) (node (lf 16175194349) (lf 138001997414414) (lf 16175194349) (lf 16175194349))) (node (node (lf 253979) (lf 10603749406) (lf 1044943972181000206) (lf 253979)) (node (lf 17114325151) (lf 139652339056726) (lf 17114325151) (lf 17114325151)) (node (lf 16980353229) (lf 7527172400960118521908) (lf 16980353229) (lf 16980353229)) (node (lf 140204444672243) (lf 1044926383417786406) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 2751782921) (lf 900827139132686376) (lf 891795194960723990) (lf 2751782921)) (node (lf 57729259970569) (lf 7822338308443889827870) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241477) (lf 7896125303430559924288) (lf 15638241477) (lf 15638241477)) (node (lf 9445872513900345131228) (lf 1130537662458789992) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 16174817449) (lf 1144026468625399884) (lf 972868784883367974) (lf 16174817449)) (node (lf 16309182611) (lf 9371846801737359360040) (lf 16309182611) (lf 16309182611)) (node (lf 15906726091) (lf 9298239994716249522262) (lf 15906726091) (lf 15906726091)) (node (lf 3244303) (lf 1062939679260966920) (lf 3244303) (lf 3244303)))) (node (node (node (lf 3154370575) (lf 3473761) (lf 1044942872669356044) (lf 3154370575)) (node (lf 417835) (lf 117659824472116) (lf 9076870070726705397868) (lf 417835)) (node (lf 119311441764553) (lf 9297978763947629002798) (lf 119311441764553) (lf 119311441764553)) (node (lf 16577880275) (lf 1130512368053829652) (lf 16577880275) (lf 16577880275))) (node (node (lf 303139) (lf 13087719478) (lf 1108015258624950286) (lf 303139)) (node (lf 1728707) (lf 7895963155152276619294) (lf 1728707) (lf 1728707)) (node (lf 1843297) (lf 9150548929844295155764) (lf 1843297) (lf 1843297)) (node (lf 9372063017957968363734) (lf 1130533261996294212) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 11611234443) (lf 1135014320024813612) (lf 9076861016248450646038) (lf 11611234443)) (node (lf 127557845983428) (lf 9372062969021915398174) (lf 127557845983428) (lf 127557845983428)) (node (lf 7449927719) (lf 9298239982621621616704) (lf 7449927719) (lf 7449927719)) (node (lf 9445881521099734106302) (lf 140754334629998) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 4094074917) (lf 1144046257687216240) (lf 1153052357631524902) (lf 4094074917)) (node (lf 102762974726248130400518164) (lf 9150593959243499175976) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104127639725) (lf 137998641561608) (lf 139104127639725) (lf 139104127639725)) (node (lf 3211559) (lf 107757508788232) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597579) (lf 3506497) (lf 1044953867785797640) (lf 1597579)) (node (lf 7986405415) (lf 94569274638376) (lf 1062958370958999622) (lf 7986405415)) (node (lf 65426915254343) (lf 7084369473998944649260) (lf 65426915254343) (lf 65426915254343)) (node (lf 7584210991) (lf 129752774836232) (lf 7584210991) (lf 7584210991))) (node (node (lf 1237015) (lf 3539313) (lf 1071938082556772366) (lf 1237015)) (node (lf 8389140541) (lf 123158187999296) (lf 8389140541) (lf 8389140541)) (node (lf 104576584825608356753915930) (lf 9371864819434403758126) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104933028069) (lf 1130531059885998102) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 8412490009117514285188) (lf 16644333688) (lf 7305793440084505690132) (lf 8412490009117514285188)) (node (lf 1630279) (lf 7084360459103108497438) (lf 1630279) (lf 1630279)) (node (lf 106994141370981130044981282) (lf 9150485880549023481910) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141303956300009) (lf 140754334302278) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 34637770711055) (lf 900827140743299136) (lf 9002902910864219226148) (lf 34637770711055)) (node (lf 6376005703) (lf 7527082322370501181480) (lf 6376005703) (lf 6376005703)) (node (lf 66528037642281) (lf 7896161338824648720460) (lf 66528037642281) (lf 66528037642281)) (node (lf 141303956250849) (lf 17179983880) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 13221666949) (lf 3457357) (lf 140753863868424) (lf 13221666949)) (node (lf 4362526773) (lf 100067101294636) (lf 1071975465952673872) (lf 4362526773)) (node (lf 135804116066455) (lf 9298059827641410191404) (lf 135804116066455) (lf 135804116066455)) (node (lf 1144045712696983726) (lf 118757658394636) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 963870386419851398) (lf 3375485) (lf 891803990382395406) (lf 963870386419851398)) (node (lf 4228309023) (lf 136353133035596) (lf 4228309023) (lf 4228309023)) (node (lf 1810525) (lf 7379517383576880857140) (lf 1810525) (lf 1810525)) (node (lf 2023543) (lf 1044925283906158628) (lf 2023543) (lf 2023543))) (node (node (lf 100617059360903) (lf 954849988058832926) (lf 8707908119275567382548) (lf 100617059360903)) (node (lf 40136939708425) (lf 7379562407478526738462) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315726437) (lf 9372026953419035902006) (lf 7315726437) (lf 7315726437)) (node (lf 2072827) (lf 1062968269717995608) (lf 2072827) (lf 2072827))) (node (node (lf 1433769) (lf 1080973869248479299) (lf 9076861023945032040484) (lf 1433769)) (node (lf 7584096337) (lf 7896071247040891846696) (lf 7584096337) (lf 7584096337)) (node (lf 136905372803273) (lf 9371909876321398472788) (lf 136905372803273) (lf 136905372803273)) (node (lf 3449251) (lf 82468740972552) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13356032135) (lf 3539287) (lf 140747420631052) (lf 13356032135)) (node (lf 8120705065) (lf 116559910174766) (lf 1153051261475323992) (lf 8120705065)) (node (lf 8120901719) (lf 9372026947921477763116) (lf 8120901719) (lf 8120901719)) (node (lf 141303419347177) (lf 127553751547918) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1302559) (lf 13087604776) (lf 118753162035214) (lf 1302559)) (node (lf 1581247) (lf 139653010145376) (lf 1581247) (lf 1581247)) (node (lf 6510338079) (lf 8855337974269622157364) (lf 6510338079) (lf 6510338079)) (node (lf 140204444672215) (lf 1130534359494672422) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 7046766629) (lf 954870334661230632) (lf 1153030366324899862) (lf 7046766629)) (node (lf 57730333745161) (lf 9298077834343338311710) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676901) (lf 9298077853035035983936) (lf 15906676901) (lf 15906676901)) (node (lf 9335178535360133824700) (lf 1071986464089030764) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1466419) (lf 1117009268907638868) (lf 1098969576328790054) (lf 1466419)) (node (lf 64327135158341) (lf 8855355982071061905448) (lf 64327135158341) (lf 64327135158341)) (node (lf 9224444023324234301610) (lf 9372026976508780085344) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408159) (lf 140748494503944) (lf 3408159) (lf 3408159)))) (node (node (node (lf 82814444134824463330082835) (lf 3162467) (lf 1098987168514752524) (lf 82814444134824463330082835)) (node (lf 1548459) (lf 138550545711156) (lf 1153056760375722092) (lf 1548459)) (node (lf 136903762043081) (lf 7896071250339426730030) (lf 136903762043081) (lf 136903762043081)) (node (lf 2007157) (lf 1130531059751780372) (lf 2007157) (lf 2007157))) (node (node (lf 1400995) (lf 13087801408) (lf 675621313334919188) (lf 1400995)) (node (lf 46734412128261) (lf 9297915704756752678942) (lf 46734412128261) (lf 46734412128261)) (node (lf 1585320401457348688) (lf 9298239976024551850036) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9372063017957162926262) (lf 140750642962500) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 8633859947400709554314) (lf 1080959579020197934) (lf 7305658340891777351716) (lf 8633859947400709554314)) (node (lf 1679437) (lf 7822194198753371848744) (lf 1679437) (lf 1679437)) (node (lf 16040927463) (lf 8855355999663247949896) (lf 16040927463) (lf 16040927463)) (node (lf 141304359002361) (lf 939622408) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 64324987297813) (lf 1144052854756982908) (lf 8781541999571487998020) (lf 64324987297813)) (node (lf 134704470319301) (lf 9298239969427482083368) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104396091597) (lf 137999715434504) (lf 139104396091597) (lf 139104396091597)) (node (lf 3326247) (lf 1098986069003108360) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 90119) (lf 3506479) (lf 1062958370958917640) (lf 90119)) (node (lf 134702859460773) (lf 100066161770526) (lf 1071964470836330564) (lf 134702859460773)) (node (lf 119311307415701) (lf 7084333445201925619756) (lf 119311307415701) (lf 119311307415701)) (node (lf 130307497500845) (lf 138001863180296) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7748434236364146507923) (lf 3211625) (lf 1062968266563715084) (lf 7748434236364146507923)) (node (lf 1564827) (lf 116560447045686) (lf 1564827) (lf 1564827)) (node (lf 1008925627905638600) (lf 7527172397661583638574) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 112434676557187077582389332) (lf 1130538756333289492) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 88253503491431971867082756) (lf 13691805772) (lf 7305649324896429572116) (lf 88253503491431971867082756)) (node (lf 117111747322053) (lf 7527046288075924013086) (lf 117111747322053) (lf 117111747322053)) (node (lf 141302345474265) (lf 7379562420672666271798) (lf 141302345474265) (lf 141302345474265)) (node (lf 8121147509) (lf 972886381565771846) (lf 8121147509) (lf 8121147509))) (node (node (lf 11611234469) (lf 900827139937992756) (lf 8781397866791225835556) (lf 11611234469)) (node (lf 100344827939109294114947140) (lf 6715398561528040243240) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911047) (lf 8855401035659521736776) (lf 16040911047) (lf 16040911047)) (node (lf 141304358969569) (lf 127550328242184) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 872488965) (lf 3227973) (lf 140751984590856) (lf 872488965)) (node (lf 100617327796375) (lf 109962437656616) (lf 8781623065464292442182) (lf 100617327796375)) (node (lf 103367511432038939215151174) (lf 7379562415175108132908) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507192090799) (lf 138005084798984) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 100615985488019) (lf 3309941) (lf 140747554865166) (lf 100615985488019)) (node (lf 16980123837) (lf 116561655005256) (lf 16980123837) (lf 16980123837)) (node (lf 1810587) (lf 9150548926545760272430) (lf 1810587) (lf 1810587)) (node (lf 136905641074869) (lf 1130538756467507222) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 25841275035655) (lf 16913031292) (lf 891794095449096212) (lf 25841275035655)) (node (lf 127007083520135) (lf 9297969747952281223198) (lf 127007083520135) (lf 127007083520135)) (node (lf 1876131) (lf 8855355989767643299894) (lf 1876131) (lf 1876131)) (node (lf 136905641238745) (lf 129752774836304) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 11142328842320922066958) (lf 1008911876090232867) (lf 1071946878650286116) (lf 11142328842320922066958)) (node (lf 5033746447) (lf 9371756729744811786280) (lf 5033746447) (lf 5033746447)) (node (lf 108807456308923179341512744) (lf 8855446073854818779212) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 9482770506747171569856) (lf 891794094777597960) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 1543577607) (lf 3539279) (lf 5368823820) (lf 1543577607)) (node (lf 8120705079) (lf 117659287601196) (lf 140753058463824) (lf 8120705079)) (node (lf 9076798002144061472918) (lf 9371864818334892130348) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 62129722695761) (lf 138004682096652) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5972877321) (lf 3506557) (lf 1098969576328445966) (lf 5972877321)) (node (lf 12953575607) (lf 136353669906516) (lf 12953575607) (lf 12953575607)) (node (lf 8389369941) (lf 7379562419573154644020) (lf 8389369941) (lf 8389369941)) (node (lf 66528440148023) (lf 1130538757407031332) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 8486285992611741450374) (lf 1080971123556745246) (lf 9002749780780306956310) (lf 8486285992611741450374)) (node (lf 48933166964745) (lf 7527172388865490616350) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315693637) (lf 7822320312737077985344) (lf 7315693637) (lf 7315693637)) (node (lf 14020088513050675347548) (lf 140751985139800) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12953428137) (lf 963882476215304259) (lf 7969876236634862157862) (lf 12953428137)) (node (lf 12396716473473078755400) (lf 7527172394363048755240) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 8855486620552901755048) (lf 9298239993616737894484) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3211529) (lf 140747554865160) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2885787659) (lf 3473755) (lf 90165322481676) (lf 2885787659)) (node (lf 499755) (lf 138550143057966) (lf 1153056759033544792) (lf 499755)) (node (lf 8120901717) (lf 9150395804158429397038) (lf 8120901717) (lf 8120901717)) (node (lf 1990771) (lf 138005084798990) (lf 1990771) (lf 1990771))) (node (node (lf 12819095703) (lf 11677491246) (lf 17180524558) (lf 12819095703)) (node (lf 565315) (lf 139654620758136) (lf 565315) (lf 565315)) (node (lf 778271) (lf 8855355988668131672116) (lf 778271) (lf 778271)) (node (lf 140204310421719) (lf 1130512371275055172) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 15637749927) (lf 1116999921246863400) (lf 1098960780235767830) (lf 15637749927)) (node (lf 128107668906183) (lf 9298113863140357341214) (lf 128107668906183) (lf 128107668906183)) (node (lf 1892455) (lf 8855401031261475225664) (lf 1892455) (lf 1892455)) (node (lf 14093884496544365527102) (lf 1108015261108060268) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 16308936883) (lf 1135024762163740739) (lf 9076770953051996094502) (lf 16308936883)) (node (lf 64327403610133) (lf 9150539916047970631720) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727060930605) (lf 138005084799003) (lf 68727060930605) (lf 68727060930605)) (node (lf 3178789) (lf 1044926379994693640) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 140750776483848) (lf 1335429)) (node (lf 1098981675319574692) (lf 116558836432926) (lf 8781623064364780814404) (lf 1098981675319574692)) (node (lf 134704470204565) (lf 9371729710346070769708) (lf 134704470204565) (lf 134704470204565)) (node (lf 8855504637150434525356) (lf 10402529288) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 117110136283269) (lf 3195245) (lf 1108015258624950284) (lf 117110136283269)) (node (lf 2056371) (lf 136351656640566) (lf 2056371) (lf 2056371)) (node (lf 1117015867454554312) (lf 8855337970971087274030) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 112434676557187076642734132) (lf 140754333892628) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 88255274414894044026257412) (lf 14362001475) (lf 8781388850795878055956) (lf 88255274414894044026257412)) (node (lf 117111747289221) (lf 7084333437505344225310) (lf 117111747289221) (lf 117111747289221)) (node (lf 1153045214564942040) (lf 8855301946572114755638) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 66528306077785) (lf 1130533262130511942) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 15906218149) (lf 1116991674574110772) (lf 7969876235535350530084) (lf 15906218149)) (node (lf 1062970472097464516) (lf 8264925063722461151272) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15503777959) (lf 9298167929425630068808) (lf 15503777959) (lf 15503777959)) (node (lf 141304358772929) (lf 107756703039496) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1409392645) (lf 3162439) (lf 140753058463752) (lf 1409392645)) (node (lf 135801968320663) (lf 123156577386536) (lf 1153049061244076102) (lf 135801968320663)) (node (lf 135804250415315) (lf 8855301941074556616748) (lf 135804250415315) (lf 135804250415315)) (node (lf 140203773485231) (lf 17181925384) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 118208171532423) (lf 3252619) (lf 90165322481678) (lf 118208171532423)) (node (lf 1135012671898681516) (lf 136352864600136) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1826971) (lf 9371954891426951331886) (lf 1826971) (lf 1826971)) (node (lf 134705544077493) (lf 1130494776941264932) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 88859811084653856798556166) (lf 756694358199435294) (lf 1044916484390387732) (lf 88859811084653856798556166)) (node (lf 1035937878814244998) (lf 7527091324072197799966) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1892515) (lf 9371900852629469298742) (lf 1892515) (lf 1892515)) (node (lf 1153058410315284696) (lf 138005084799056) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 16040452267) (lf 1116999922857476160) (lf 8560262117887677497380) (lf 16040452267)) (node (lf 12322848423588385046542) (lf 7896026211044618059816) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 136905372803303) (lf 9372026965513663807564) (lf 136905372803303) (lf 136905372803303)) (node (lf 3187075) (lf 1062930883167813640) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617368583) (lf 3375445) (lf 17179983884) (lf 2617368583)) (node (lf 4362510377) (lf 138550008840236) (lf 1108019656671526992) (lf 4362510377)) (node (lf 48934106603593) (lf 9150539918246993887276) (lf 48934106603593) (lf 48934106603593)) (node (lf 1657386792527921232) (lf 137999849668622) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 729109) (lf 3441023) (lf 1071964470836232206) (lf 729109)) (node (lf 17114325175) (lf 131955757547606) (lf 17114325175) (lf 17114325175)) (node (lf 16980386013) (lf 9150449850652492824628) (lf 16980386013) (lf 16980386013)) (node (lf 69826975031351) (lf 1130512369261789222) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 2751782949) (lf 878296496611885096) (lf 8707745990788493377558) (lf 2751782949)) (node (lf 44535120437257) (lf 9150485867354883948574) (lf 44535120437257) (lf 44535120437257)) (node (lf 6778560549) (lf 9150485886046581620800) (lf 6778560549) (lf 6778560549)) (node (lf 114852565098911132447113276) (lf 1130533264412213352) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 16174817453) (lf 1117004870861127756) (lf 8781541983078813581350) (lf 16174817453)) (node (lf 16309199059) (lf 8855337967672552390696) (lf 16309199059) (lf 16309199059)) (node (lf 1925227) (lf 9150593984532266614870) (lf 1925227) (lf 1925227)) (node (lf 3195149) (lf 90165322481672) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1207006484530044938) (lf 3375457) (lf 891803990382395404) (lf 1207006484530044938)) (node (lf 516139) (lf 109963242962996) (lf 9076897090125446414440) (lf 516139)) (node (lf 8120901705) (lf 7896026214343152943150) (lf 8120901705) (lf 8120901705)) (node (lf 16577896691) (lf 1130485979774369812) (lf 16577896691) (lf 16577896691))) (node (node (lf 1843359) (lf 13087703092) (lf 1062977062656868366) (lf 1843359)) (node (lf 1614019) (lf 7084306415907579953182) (lf 1614019) (lf 1614019)) (node (lf 17114587351) (lf 9298113875234985246772) (lf 17114587351) (lf 17114587351)) (node (lf 140204310323383) (lf 1130522266879852612) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 3154468875) (lf 900827139401121836) (lf 8781623039076013375510) (lf 3154468875)) (node (lf 127556839325892) (lf 9150666011339979096094) (lf 127556839325892) (lf 127556839325892)) (node (lf 7047274535) (lf 9150593972437638709312) (lf 7047274535) (lf 7047274535)) (node (lf 141304358887647) (lf 1130537662861443182) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 8929043885775664726162) (lf 1135039058432458864) (lf 1153049059096592422) (lf 8929043885775664726162)) (node (lf 102762089264516544363790356) (lf 9150548923247225389096) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104396091627) (lf 10401988616) (lf 139104396091627) (lf 139104396091627)) (node (lf 3309861) (lf 1107976775717404680) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335431) (lf 3375425) (lf 130849266335752) (lf 1335431)) (node (lf 1098981675319459988) (lf 136350046027806) (lf 1153051260133146692) (lf 1098981675319459988)) (node (lf 9003002017000365523092) (lf 7896017206044386557996) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1957999) (lf 138003205521416) (lf 1957999) (lf 1957999))) (node (node (lf 954862087049461892) (lf 3408241) (lf 747678904554258446) (lf 954862087049461892)) (node (lf 1548349) (lf 112163071557696) (lf 1548349) (lf 1548349)) (node (lf 761883) (lf 8855355985369596788782) (lf 761883) (lf 761883)) (node (lf 139104664576213) (lf 1130512368188047382) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 99517413499013) (lf 16107462768) (lf 7969741118750436147220) (lf 99517413499013)) (node (lf 8412634141899923931268) (lf 9150368773764572102686) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 843843) (lf 7896107283534492270646) (lf 843843) (lf 843843)) (node (lf 141303956300021) (lf 1130538759688732742) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1433647) (lf 1116992774085738550) (lf 891802891542118436) (lf 1433647)) (node (lf 1062970472097464516) (lf 6715425583125804515368) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 66527500738633) (lf 9372026963314640552008) (lf 66527500738633) (lf 66527500738633)) (node (lf 141304224686305) (lf 127550328258568) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 4630683653) (lf 3342663) (lf 1108016358136594440) (lf 4630683653)) (node (lf 1107986125593821334) (lf 139649252048936) (lf 1153055658313941062) (lf 1107986125593821334)) (node (lf 119311441649815) (lf 7822320301741961707564) (lf 119311441649815) (lf 119311441649815)) (node (lf 1080995317913796782) (lf 138001863180300) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 963857191810515078) (lf 3449251) (lf 1098968476816801806) (lf 963857191810515078)) (node (lf 4362592287) (lf 117661435084876) (lf 4362592287) (lf 4362592287)) (node (lf 2056395) (lf 9372062977818008420398) (lf 2056395) (lf 2056395)) (node (lf 9150688575524852891828) (lf 137999715794980) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 127005338443943) (lf 864780749256523806) (lf 8707836061681529323540) (lf 127005338443943)) (node (lf 44535120453701) (lf 9150404802561591132190) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990851) (lf 9298167919530025418806) (lf 1990851) (lf 1990851)) (node (lf 2056315) (lf 17181925456) (lf 2056315) (lf 2056315))) (node (node (lf 1071961176664260774) (lf 954873077803057219) (lf 8707908128071660404772) (lf 1071961176664260774)) (node (lf 7583965261) (lf 7379562412976084877352) (lf 7583965261) (lf 7583965261)) (node (lf 136905372803301) (lf 8855401042256591503444) (lf 136905372803301) (lf 136905372803301)) (node (lf 3318163) (lf 140747420631048) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4765048839) (lf 3408215) (lf 882786895388639244) (lf 4765048839)) (node (lf 8120606761) (lf 105564793733166) (lf 1153049062452035672) (lf 8120606761)) (node (lf 66526963769431) (lf 8855446056262632734764) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303419363561) (lf 10402529294) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1302683) (lf 13087522846) (lf 1071965570347876366) (lf 1302683)) (node (lf 9371810785588483047582) (lf 131956428636256) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6510338135) (lf 7822320306140008218676) (lf 6510338135) (lf 6510338135)) (node (lf 136905775538391) (lf 1130531060959739942) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 7046766631) (lf 918826688060915747) (lf 7969885235038023893014) (lf 7046766631)) (node (lf 57730333810761) (lf 7896125284738862252062) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638241445) (lf 8265060184905422045248) (lf 15638241445) (lf 15638241445)) (node (lf 9445872513900345131196) (lf 1130538761970434152) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1974441) (lf 963886874261880899) (lf 1044926379995037734) (lf 1974441)) (node (lf 8929188018558074372242) (lf 7822338313941447966760) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 15906726059) (lf 9372026971011221946454) (lf 15906726059) (lf 15906726059)) (node (lf 3424531) (lf 1071946878649925640) (lf 3424531) (lf 3424531)))) (node (node (node (lf 9961448981879698046982) (lf 3490145) (lf 108857020432396) (lf 9961448981879698046982)) (node (lf 94905178124558540946620442) (lf 123157382692916) (lf 1153052362329145452) (lf 94905178124558540946620442)) (node (lf 136903762043093) (lf 9371765740242601426990) (lf 136903762043093) (lf 136903762043093)) (node (lf 16577880243) (lf 85222083919892) (lf 16577880243) (lf 16577880243))) (node (node (lf 319523) (lf 12885426211) (lf 1108016358136594446) (lf 319523)) (node (lf 1613893) (lf 8264898036627138740254) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517712) (lf 9298122882434240004148) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9372063017957968363702) (lf 1130534361507938372) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 15772000427) (lf 1144008874291871788) (lf 1153051257046138902) (lf 15772000427)) (node (lf 630859) (lf 7084324435803647606824) (lf 630859) (lf 630859)) (node (lf 7986798663) (lf 9372026958916594040896) (lf 7986798663) (lf 7986798663)) (node (lf 9445881521099733975230) (lf 1130538762775740532) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3557072917) (lf 1144046255204073539) (lf 891820483728162884) (lf 3557072917)) (node (lf 119311307530437) (lf 9298167911833444024360) (lf 119311307530437) (lf 119311307530437)) (node (lf 130307900154029) (lf 85222217662472) (lf 130307900154029) (lf 130307900154029)) (node (lf 3227943) (lf 972885277557686280) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335443) (lf 3522881) (lf 1062968266563715080) (lf 1335443)) (node (lf 7986405399) (lf 95668786282536) (lf 1071965570347958342) (lf 7986405399)) (node (lf 48934106488855) (lf 7379517379178834346028) (lf 48934106488855) (lf 48934106488855)) (node (lf 69826438324271) (lf 138004547862536) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 3691241495) (lf 3178869) (lf 891795194289242126) (lf 3691241495)) (node (lf 4094074925) (lf 131954281152576) (lf 4094074925) (lf 4094074925)) (node (lf 1827037) (lf 7896161322331974303790) (lf 1827037) (lf 1827037)) (node (lf 139104933028053) (lf 1062934734277804054) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 8412526037914533249156) (lf 16643981379) (lf 882786896194338836) (lf 8412526037914533249156)) (node (lf 5839069255) (lf 7822230222052832739358) (lf 5839069255) (lf 5839069255)) (node (lf 1892581) (lf 9298059833138968330294) (lf 1892581) (lf 1892581)) (node (lf 141303956299993) (lf 118757658394704) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 61027123585063) (lf 918839882200670272) (lf 1153030367264423972) (lf 61027123585063)) (node (lf 7449747527) (lf 8264952085320225423400) (lf 7449747527) (lf 7449747527)) (node (lf 62129453998121) (lf 8855392030659290234956) (lf 62129453998121) (lf 62129453998121)) (node (lf 141303956250817) (lf 675621309442588680) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 13221798021) (lf 3490125) (lf 81365202747404) (lf 13221798021)) (node (lf 3691421737) (lf 105564659515436) (lf 140751984590928) (lf 3691421737)) (node (lf 9076798002144061571270) (lf 9371846803936382615596) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1974385) (lf 138003205521420) (lf 1974385) (lf 1974385))) (node (node (lf 1543675913) (lf 3391869) (lf 91264834125838) (lf 1543675913)) (node (lf 8523341879) (lf 138552156323916) (lf 8523341879) (lf 8523341879)) (node (lf 6510321749) (lf 7896026217641687826484) (lf 6510321749) (lf 6510321749)) (node (lf 69827109511283) (lf 1130531060825522212) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 127005875364007) (lf 963877533244899358) (lf 8781695095570539806740) (lf 127005875364007)) (node (lf 48933703852103) (lf 7896071241543333707806) (lf 48933703852103) (lf 48933703852103)) (node (lf 7852597349) (lf 9298276005921082507318) (lf 7852597349) (lf 7852597349)) (node (lf 2089211) (lf 1130533263338471512) (lf 2089211) (lf 2089211))) (node (node (lf 16174669993) (lf 1080973874818842696) (lf 1153051257985663012) (lf 16174669993)) (node (lf 53331750395977) (lf 8265006128515753967656) (lf 53331750395977) (lf 53331750395977)) (node (lf 136905372803241) (lf 8855446078252865290324) (lf 136905372803241) (lf 136905372803241)) (node (lf 3482023) (lf 972859988789870600) (lf 3482023) (lf 3482023)))) (node (node (node (lf 108862792450183) (lf 3277145) (lf 972859988789870604) (lf 108862792450183)) (node (lf 991297) (lf 117659421818926) (lf 9076870059731589120088) (lf 991297)) (node (lf 53332287332425) (lf 9298276000423524368428) (lf 53332287332425) (lf 53332287332425)) (node (lf 16175177961) (lf 138004279394318) (lf 16175177961) (lf 16175177961))) (node (node (lf 10551816850382935736334) (lf 11544059948) (lf 127550328799246) (lf 10551816850382935736334)) (node (lf 17248559295) (lf 136355548954736) (lf 17248559295) (lf 17248559295)) (node (lf 778327) (lf 9150485879449511854132) (lf 778327) (lf 778327)) (node (lf 140204444672183) (lf 1130537658029604902) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 57727112224777) (lf 963877533915988008) (lf 972859988790345750) (lf 57727112224777)) (node (lf 99135754527527676485877828) (lf 9371864810638310735902) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443547845) (lf 7896161332227578953792) (lf 16443547845) (lf 16443547845)) (node (lf 2089087) (lf 1130534364192292972) (lf 2089087) (lf 2089087))) (node (node (lf 3691421747) (lf 1135023667417153620) (lf 140748629082150) (lf 3691421747)) (node (lf 46734814781461) (lf 9150503887250951602216) (lf 46734814781461) (lf 46734814781461)) (node (lf 1941613) (lf 9298276037806919712880) (lf 1941613) (lf 1941613)) (node (lf 3440927) (lf 882796790993436680) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10134659219) (lf 3195235) (lf 118753162035212) (lf 10134659219)) (node (lf 1548443) (lf 139650057355316) (lf 1153055660998295662) (lf 1548443)) (node (lf 123709622493385) (lf 8265006131814288850990) (lf 123709622493385) (lf 123709622493385)) (node (lf 68727329415253) (lf 1062934734143586324) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1466531) (lf 13422362691) (lf 7969669061156398088212) (lf 1466531)) (node (lf 97926090784102505085681668) (lf 9371702681051725103134) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1585320401457315920) (lf 9372026952319524274228) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9372058511608756486326) (lf 140750642700356) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1417261) (lf 1144009973803499566) (lf 747687703466000420) (lf 1417261)) (node (lf 59928820162629) (lf 7895981175048344272936) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577798375) (lf 9371864833728054919240) (lf 16577798375) (lf 16577798375)) (node (lf 141304359002353) (lf 81365202731016) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 99517816152213) (lf 92369580261406) (lf 1153030369411907652) (lf 99517816152213)) (node (lf 117112149942421) (lf 9372026945722454507560) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104396091565) (lf 91269867290632) (lf 139104396091565) (lf 139104396091565)) (node (lf 3391789) (lf 140750642249736) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522863) (lf 1071965570347876360) (lf 77978150488493595035746308)) (node (lf 134702859460757) (lf 105563719991326) (lf 140750642348100) (lf 134702859460757)) (node (lf 134704738771093) (lf 7527055302971760164908) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104127393965) (lf 108856348991496) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1220629) (lf 3260777) (lf 1071975465952673804) (lf 1220629)) (node (lf 2056383) (lf 117659958689846) (lf 2056383) (lf 2056383)) (node (lf 1117015867454570708) (lf 7822320302841473335342) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 112434676557187077582389300) (lf 140747420688404) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 88255274414894044227608610) (lf 14227767363) (lf 738671708118220820) (lf 88255274414894044227608610)) (node (lf 125907840344261) (lf 9150359766565317345310) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101305049) (lf 7527136373262611120182) (lf 15101305049) (lf 15101305049)) (node (lf 66528440295513) (lf 1130522267014070342) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 15906218155) (lf 954870335466537012) (lf 1153012775078117412) (lf 15906218155)) (node (lf 100344827939109294114947084) (lf 7084333443002902364200) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911015) (lf 9150548940839411433544) (lf 16040911015) (lf 16040911015)) (node (lf 141304358969537) (lf 81365202747400) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1409359877) (lf 3260741) (lf 1062977062656868360) (lf 1409359877)) (node (lf 135801968418967) (lf 112161460944936) (lf 1153040265150922822) (lf 135801968418967)) (node (lf 103366625961301253300994070) (lf 7527136367765052981292) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140203907735783) (lf 135250333057032) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 118208171532435) (lf 3342709) (lf 747687700647411726) (lf 118208171532435)) (node (lf 12685058221) (lf 117661166649416) (lf 12685058221) (lf 12685058221)) (node (lf 1827027) (lf 9371909855430677545006) (lf 1827027) (lf 1827027)) (node (lf 139104664461525) (lf 140747891458070) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 56628003282983) (lf 17046986878) (lf 8707754996888236507156) (lf 56628003282983)) (node (lf 127008023044231) (lf 9371756724247253647390) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925351) (lf 9371864823832450269238) (lf 1925351) (lf 1925351)) (node (lf 141303956185305) (lf 138004547862608) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 11142328850567594852366) (lf 1008911880586788928) (lf 1098968476817162276) (lf 11142328850567594852366)) (node (lf 7449698319) (lf 7084369471799921393704) (lf 7449698319) (lf 7449698319)) (node (lf 108807751456828358694338600) (lf 9298167931624653324364) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 9482770506746634698944) (lf 81369229328392) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 2617319431) (lf 3211601) (lf 118753161494540) (lf 2617319431)) (node (lf 450601) (lf 123156845821996) (lf 1108015258624950352) (lf 450601)) (node (lf 9076798001593970114710) (lf 7896161321232462676012) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1657386792662171752) (lf 138005084798988) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 729111) (lf 3359103) (lf 140748628738062) (lf 729111)) (node (lf 17114341567) (lf 138552693194836) (lf 17114341567) (lf 17114341567)) (node (lf 8389369933) (lf 7822284277342989189172) (lf 8389369933) (lf 8389369933)) (node (lf 69826975260759) (lf 140748495478820) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 8486322021408760414342) (lf 1134993975838007326) (lf 7305658333195195957270) (lf 8486322021408760414342)) (node (lf 57729259986953) (lf 7896107270340352737310) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693605) (lf 7896107289032050409536) (lf 7315693605) (lf 7315693605)) (node (lf 14020088513050675347516) (lf 140751984877656) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1417385) (lf 1080976068271767619) (lf 9002893904764476096550) (lf 1417385)) (node (lf 1728595) (lf 7822320299542938452008) (lf 1728595) (lf 1728595)) (node (lf 9150634525732254580904) (lf 9298276022413756923988) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3227913) (lf 747687700647411720) (lf 3227913) (lf 3227913)))) (node (node (node (lf 111062084173963) (lf 3490139) (lf 1062939679260966924) (lf 111062084173963)) (node (lf 499739) (lf 139649654702126) (lf 9076861061328427384936) (lf 499739)) (node (lf 66526963769417) (lf 7084369475098456277038) (lf 66526963769417) (lf 66526963769417)) (node (lf 7986913395) (lf 138005219033102) (lf 7986913395) (lf 7986913395))) (node (node (lf 14966579351) (lf 13087653934) (lf 1044953867785797646) (lf 14966579351)) (node (lf 581699) (lf 139654889193596) (lf 581699) (lf 581699)) (node (lf 8523603999) (lf 9371864822732938641460) (lf 8523603999) (lf 8523603999)) (node (lf 140204310421687) (lf 107762542051396) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 15637749925) (lf 1135014319756378152) (lf 140747555340310) (lf 15637749925)) (node (lf 128107668906181) (lf 9371900839435329765406) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449944167) (lf 9150548936441364922432) (lf 7449944167) (lf 7449944167)) (node (lf 115457101795695841518534718) (lf 1108015258960576620) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12282388627) (lf 1144031964036055126) (lf 1153040263003439142) (lf 12282388627)) (node (lf 51132995510293) (lf 9298113868637915480104) (lf 51132995510293) (lf 51132995510293)) (node (lf 62129722466349) (lf 17181925403) (lf 62129722466349) (lf 62129722466349)) (node (lf 3195173) (lf 1062940778772611080) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 118753162035208) (lf 1597573)) (node (lf 1098981675319574676) (lf 117658348077086) (lf 1153040265016705092) (lf 1098981675319574676)) (node (lf 9003002018649834406084) (lf 6715425585324827770924) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9298240007368015970476) (lf 16844980232) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 98966046916740) (lf 3244397) (lf 140753326931980) (lf 98966046916740)) (node (lf 1400987) (lf 138550679928886) (lf 1400987) (lf 1400987)) (node (lf 778333) (lf 9298059828740921819182) (lf 778333) (lf 778333)) (node (lf 139104933028083) (lf 1130493676490096662) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 99517413531813) (lf 14362894422) (lf 1153011674492731412) (lf 99517413531813)) (node (lf 125907840311429) (lf 7379481342685233922078) (lf 125907840311429) (lf 125907840311429)) (node (lf 843877) (lf 9150449851752004452406) (lf 843877) (lf 843877)) (node (lf 8121131113) (lf 1071965573368102982) (lf 8121131113) (lf 8121131113))) (node (node (lf 15906349229) (lf 1116999922052169780) (lf 8560172045895129923620) (lf 15906349229)) (node (lf 120960038027460) (lf 8855220874082240544808) (lf 120960038027460) (lf 120960038027460)) (node (lf 9076870068535266164902) (lf 9371954905720602493000) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141304224751857) (lf 108856348885000) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 2483134469) (lf 3211591) (lf 1108015258624950280) (lf 2483134469)) (node (lf 855784546461073558) (lf 131952670539816) (lf 9076861042636729712710) (lf 855784546461073558)) (node (lf 119311441748119) (lf 9150449846254446313516) (lf 119311441748119) (lf 119311441748119)) (node (lf 140203773452463) (lf 137998641561612) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 118209782210711) (lf 3277175) (lf 972867685371379726) (lf 118209782210711)) (node (lf 1564735) (lf 138551887888456) (lf 1564735) (lf 1564735)) (node (lf 1728715) (lf 9150666020136072118318) (lf 1728715) (lf 1728715)) (node (lf 9298276040563618513108) (lf 1130511269615927332) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 88859811120682653817520134) (lf 878296495940796446) (lf 1062930883168305172) (lf 88859811120682653817520134)) (node (lf 8486466154191170060422) (lf 7822239229252087496734) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990891) (lf 8265105215404137693238) (lf 1990891) (lf 1990891)) (node (lf 1121531563521933528) (lf 138005219033168) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12819226791) (lf 1144019869408149568) (lf 8781623046772594769956) (lf 12819226791)) (node (lf 12322920488879407054862) (lf 8264961092519480180776) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 132506789404873) (lf 9372062994310682837068) (lf 132506789404873) (lf 132506789404873)) (node (lf 3195139) (lf 1071938082556772360) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4764852231) (lf 3391829) (lf 675621309442588684) (lf 4764852231)) (node (lf 532533) (lf 139649520484396) (lf 8781695132953935151192) (lf 532533)) (node (lf 66526426882133) (lf 8265105209906579554348) (lf 66526426882133) (lf 66526426882133)) (node (lf 132507192107241) (lf 138001863180302) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 729097) (lf 3473791) (lf 108857020432398) (lf 729097)) (node (lf 12819226783) (lf 136353804124246) (lf 12819226783) (lf 12819226783)) (node (lf 14832804045) (lf 9298023803242437673012) (lf 14832804045) (lf 14832804045)) (node (lf 113039213253971786519593014) (lf 137999850012710) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 22542605918217) (lf 783718705078321192) (lf 8781532967083465801750) (lf 22542605918217)) (node (lf 57730333745221) (lf 9298059819944828796958) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906709733) (lf 9298059838636526469184) (lf 15906709733) (lf 15906709733)) (node (lf 141304224719085) (lf 1071984265065775208) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1974445) (lf 1135019269370642508) (lf 9002902911963730853926) (lf 1974445)) (node (lf 14295916691) (lf 9150485872852442087464) (lf 14295916691) (lf 14295916691)) (node (lf 7449976939) (lf 9298167937122211463254) (lf 7449976939) (lf 7449976939)) (node (lf 3244301) (lf 972867685371379720) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1207006484530044932) (lf 3408225) (lf 972868784883023884) (lf 1207006484530044932)) (node (lf 516123) (lf 112162266251316) (lf 1153055660595642472) (lf 516123)) (node (lf 103972048137830297584173128) (lf 8855256906177794457646) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 16443662547) (lf 1130493676355878932) (lf 16443662547) (lf 16443662547))) (node (node (lf 1843393) (lf 12215148598) (lf 1071984262045827086) (lf 1843393)) (node (lf 1630403) (lf 7379454321087469649950) (lf 1630403) (lf 1630403)) (node (lf 14967038111) (lf 9371900851529957670964) (lf 14967038111) (lf 14967038111)) (node (lf 140204310192311) (lf 1130531062973005892) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 7181033515) (lf 918841537910636588) (lf 1153040261929697302) (lf 7181033515)) (node (lf 1044953874296258756) (lf 9372026940224896368670) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7986864231) (lf 9298167925027583557696) (lf 7986864231) (lf 7986864231)) (node (lf 141304358887615) (lf 1130538762373087342) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1482805) (lf 1135039055815114819) (lf 9076861025044543668262) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 9298122875837170237480) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507057873101) (lf 16844439560) (lf 132507057873101) (lf 132507057873101)) (node (lf 3326245) (lf 140748628738056) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597575) (lf 3408193) (lf 134148203872264) (lf 1597575)) (node (lf 1499191) (lf 138549069316126) (lf 972886377069412422) (lf 1499191)) (node (lf 9003002018649834291348) (lf 9150395803058917769260) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8523751535) (lf 127553751547912) (lf 8523751535) (lf 8523751535))) (node (node (lf 954862087049461892) (lf 3457393) (lf 81369229328398) (lf 954862087049461892)) (node (lf 4362575925) (lf 116561118134336) (lf 4362575925) (lf 4362575925)) (node (lf 778323) (lf 9150503890549486485550) (lf 778323) (lf 778323)) (node (lf 139104664576181) (lf 137998776270870) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 125906229502117) (lf 16107044931) (lf 9002758786880050085908) (lf 125906229502117)) (node (lf 8412670170696942895236) (lf 9297942726354516951070) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 876611) (lf 8265042165009354391606) (lf 876611) (lf 876611)) (node (lf 136905775554793) (lf 140750777180230) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 25841409253391) (lf 1116992771199623222) (lf 8560181053094384680996) (lf 25841409253391)) (node (lf 129757137707204) (lf 7084360464600666636328) (lf 129757137707204) (lf 129757137707204)) (node (lf 57731139051561) (lf 9372062992111659581512) (lf 57731139051561) (lf 57731139051561)) (node (lf 141304224686273) (lf 130849265795080) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 4630814725) (lf 3375433) (lf 140753461166088) (lf 4630814725)) (node (lf 1107989974220062870) (lf 95669054717996) (lf 1044953867785797712) (lf 1107989974220062870)) (node (lf 135804250415255) (lf 7896107278036934131756) (lf 135804250415255) (lf 135804250415255)) (node (lf 1144046262788374702) (lf 138001997414412) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 963870386419851410) (lf 3187075) (lf 140748494503950) (lf 963870386419851410)) (node (lf 8523358271) (lf 123158993305676) (lf 8523358271) (lf 8523358271)) (node (lf 1663131) (lf 9372080992216517935150) (lf 1663131) (lf 1663131)) (node (lf 9298262528114529304756) (lf 972867689868099620) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 100616656707719) (lf 878307491057238046) (lf 8781623037976501747732) (lf 100616656707719)) (node (lf 48933166964805) (lf 9297978755151535980574) (lf 48933166964805) (lf 48933166964805)) (node (lf 8929278100447367282850) (lf 9371954895824997842998) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1024123) (lf 1044953871208480856) (lf 1024123) (lf 1024123))) (node (node (lf 11745468585) (lf 954873085252239432) (lf 8781695104366632828964) (lf 11745468585)) (node (lf 6510223433) (lf 7527136365566029725736) (lf 6510223433) (lf 6510223433)) (node (lf 136904835899593) (lf 9150548947436481200212) (lf 136904835899593) (lf 136904835899593)) (node (lf 3350935) (lf 747680004065902600) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 3424599) (lf 891794094777597964) (lf 11208417415)) (node (lf 991285) (lf 109962840309806) (lf 8781713147352444665944) (lf 991285)) (node (lf 6510288983) (lf 9298167914032467279916) (lf 6510288983) (lf 6510288983)) (node (lf 16175194345) (lf 16844980238) (lf 16175194345) (lf 16175194345))) (node (node (lf 1269907) (lf 11275624488) (lf 1107994367903711246) (lf 1269907)) (node (lf 1581121) (lf 136354475212896) (lf 1581121) (lf 1581121)) (node (lf 794719) (lf 7896107282434980642868) (lf 794719) (lf 794719)) (node (lf 136905775538359) (lf 1062940781927301158) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 57727112241161) (lf 918826693899681832) (lf 8560181045397803286550) (lf 57727112241161)) (node (lf 48933703852041) (lf 8855355976573503766558) (lf 48933703852041) (lf 48933703852041)) (node (lf 16443613413) (lf 8855355995265201438784) (lf 16443613413) (lf 16443613413)) (node (lf 9445872513900345000124) (lf 140753058881640) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1974465) (lf 963886881576763476) (lf 1062940778772955174) (lf 1974465)) (node (lf 1744981) (lf 7896125290236420390952) (lf 1744981) (lf 1744981)) (node (lf 16040943819) (lf 9372081014206750490710) (lf 16040943819) (lf 16040943819)) (node (lf 3424537) (lf 1098968476816801800) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1543675923) (lf 3514795) (lf 1044943972181000204) (lf 1543675923)) (node (lf 1564861) (lf 131953475846196) (lf 9076897092324469669996) (lf 1564861)) (node (lf 123709622509769) (lf 7379562416274619760686) (lf 123709622509769) (lf 123709622509769)) (node (lf 16309182643) (lf 137998642053140) (lf 16309182643) (lf 16309182643))) (node (node (lf 1351843) (lf 12886237248) (lf 140753461166094) (lf 1351843)) (node (lf 46734412161093) (lf 8855193846986918133790) (lf 46734412161093) (lf 46734412161093)) (node (lf 12986944728738600517712) (lf 8855446060660679245876) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9372063017957968232630) (lf 1130538759554515012) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 11745452171) (lf 864786796906020910) (lf 1153052356557783062) (lf 11745452171)) (node (lf 15772262603) (lf 7379472340983537303592) (lf 15772262603) (lf 15772262603)) (node (lf 7986798631) (lf 9372062987713613070400) (lf 7986798631) (lf 7986798631)) (node (lf 9445881521099197104318) (lf 140754334679156) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 7852171301) (lf 1144050655733727352) (lf 7969885260326791331908) (lf 7852171301)) (node (lf 134704738771155) (lf 9371954888128416448552) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104396091621) (lf 137998775795720) (lf 139104396091621) (lf 139104396091621)) (node (lf 3260711) (lf 1044942872669356040) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1597587) (lf 3547567) (lf 1071975465952673800) (lf 1597587)) (node (lf 65424633258023) (lf 98967321215016) (lf 140750776565830) (lf 65424633258023)) (node (lf 65426915254295) (lf 8855256905078282829868) (lf 65426915254295) (lf 65426915254295)) (node (lf 7449960495) (lf 130852286480392) (lf 7449960495) (lf 7449960495))) (node (node (lf 5838725143) (lf 3195253) (lf 82468740972558) (lf 5838725143)) (node (lf 8389107765) (lf 136352327729216) (lf 8389107765) (lf 8389107765)) (node (lf 1810643) (lf 8855392014166615818286) (lf 1810643) (lf 1810643)) (node (lf 139104933028021) (lf 1130533258909286422) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 8412526040113556504708) (lf 16644595832) (lf 8560172037099036901396) (lf 8412526040113556504708)) (node (lf 98531217821732469624815622) (lf 7896017198347805163550) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925349) (lf 9371846809433940754486) (lf 1925349) (lf 1925349)) (node (lf 136905775456473) (lf 138003205521488) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 61026049777679) (lf 918841539252813888) (lf 972867685371740196) (lf 61026049777679)) (node (lf 5436399631) (lf 8855247895680004816936) (lf 5436399631) (lf 5436399631)) (node (lf 66527500509225) (lf 9150539935839179931724) (lf 66527500509225) (lf 66527500509225)) (node (lf 141303956119745) (lf 738671705165299720) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 107763146588293) (lf 3359055) (lf 90162369511436) (lf 107763146588293)) (node (lf 450613) (lf 109962706092076) (lf 1062977062656868432) (lf 450613)) (node (lf 8191327264458147414166) (lf 8265060173910305767468) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 62129856946281) (lf 138004279394316) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 188437) (lf 3416479) (lf 972868784883023886) (lf 188437)) (node (lf 4228243487) (lf 139651667968076) (lf 4228243487) (lf 4228243487)) (node (lf 6510321741) (lf 8855256909476329340980) (lf 6510321741) (lf 6510321741)) (node (lf 66528440377431) (lf 1062939682415673380) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 127005338427527) (lf 1008895937332641822) (lf 9076861015148939018260) (lf 127005338427527)) (node (lf 57729796874311) (lf 8265006123018195828766) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047258181) (lf 9372062982216054931510) (lf 7047258181) (lf 7047258181)) (node (lf 2056435) (lf 1130534362850115672) (lf 2056435) (lf 2056435))) (node (node (lf 1581231) (lf 1144024267454660680) (lf 1153052357497307172) (lf 1581231)) (node (lf 62127843418185) (lf 8855301938875533361192) (lf 62127843418185) (lf 62127843418185)) (node (lf 136904835670185) (lf 9298167936022699835476) (lf 136904835670185) (lf 136904835670185)) (node (lf 3547567) (lf 1062931982679457800) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4899282953) (lf 3359067) (lf 747687700647411724) (lf 4899282953)) (node (lf 991273) (lf 123156980039726) (lf 1153052360986968152) (lf 991273)) (node (lf 66526963769429) (lf 9372080991117006307372) (lf 66526963769429) (lf 66526963769429)) (node (lf 17248952557) (lf 129752774836238) (lf 17248952557) (lf 17248952557))) (node (node (lf 10551960982613777399830) (lf 11543273516) (lf 129749620490254) (lf 10551960982613777399830)) (node (lf 1581245) (lf 138554572243056) (lf 1581245) (lf 1581245)) (node (lf 8523604055) (lf 9298059832039456702516) (lf 8523604055) (lf 8523604055)) (node (lf 136905775440087) (lf 1130538757541249062) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 7046766601) (lf 1080956280485314600) (lf 1044917583902015510) (lf 7046766601)) (node (lf 99135164195684672269221896) (lf 8265096195010743402526) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443547813) (lf 8265096213702441074752) (lf 16443547813) (lf 16443547813)) (node (lf 14093884496544902529118) (lf 1099008061853302892) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 7717969971) (lf 1144030864524427348) (lf 8560262118987189125158) (lf 7717969971)) (node (lf 64327135158293) (lf 9298077839840896450600) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727060930667) (lf 9372063014101892137072) (lf 68727060930667) (lf 68727060930667)) (node (lf 3473695) (lf 891803990382395400) (lf 3473695) (lf 3473695)))) (node (node (node (lf 14161191059) (lf 3309923) (lf 127550328799244) (lf 14161191059)) (node (lf 2056381) (lf 105565330604086) (lf 1153056760509939822) (lf 2056381)) (node (lf 136904298930389) (lf 8855301942174068244526) (lf 136904298930389) (lf 136904298930389)) (node (lf 68727597867093) (lf 1130533258775068692) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1351717) (lf 13423370312) (lf 1153003977911222292) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 6641602572536254922782) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401323098192) (lf 9298276004821570879540) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 2039929) (lf 140754334285892) (lf 2039929) (lf 2039929))) (node (node (lf 59926403915789) (lf 1144009971319988270) (lf 7969741127546529169444) (lf 59926403915789)) (node (lf 44535388872717) (lf 8264916056523206393896) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257863) (lf 8855392028460266979400) (lf 15638257863) (lf 15638257863)) (node (lf 141304359002337) (lf 91262015340552) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 134702322573477) (lf 94568603549726) (lf 972885277557784644) (lf 134702322573477)) (node (lf 134705007239381) (lf 9298275998224501112872) (lf 134705007239381) (lf 134705007239381)) (node (lf 132507057627309) (lf 137999849668616) (lf 132507057627309) (lf 132507057627309)) (node (lf 3457325) (lf 108857020432392) (lf 3457325) (lf 3457325)))))))
set_option maxRecDepth 524288 in
private def p34130 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f9600480170aba100c18b53dba7b6121a417d2d5105d4f8e02c93e18186450a9efc86b0ff14f76254838ca7b7142c8d553d9a0ca01829ebc53b0b4d4f562c186fd0a5e18ea9e9d36511054f4629786aea79f0b942a483e106014f36067919e888b1bd431685368887110c2538444a5f3016c97c53cb879611029e4c66d0aba14da9e3c3e3060121ee176887aa78b088419453c39026222c2d153c186660d842d393bf8a7e462a832c029004a41929dec57508460c7a11bc86b0f9108d611a8281046d4d660799358865303d419453bb81ea086c0aa812f26fa16a23fac6350c761e0c3ba47d380ea1fd445687d2a77310d419753b78016002405953b5801202d2194c56d00a204ba10ac2ef0651084610a827904214b4e02d92d2a76710cc19453b1a762333c1508c10a7630a6c14b8299183102ee251849d059a1dd205bc0bb002602da35cc6dd08111ace12f82591999023e03e808e8c271ae429086b28c1f184c28f860ea75f09fc13b877f0eed4eb626583968fff22643ff53ab8ad6169a9d4c16b034d4e9e2b0811e87fb0ff425c53a58cda1ac29d1c2c9045d4e8603e80b4a73f48ec91b863f24714e6e409888a8ffb4e6c3fe539d8ab24b0a084c0f3005e05fc08446fb8e7a1cec3d246f78dee14a437d539b917e232a466c58b0291202646688b510114e662c187690de94e5e37a86f3045a10fa9cac3cd0cf1227e45c889ea72703ec0b98020a723086c0974015802a14da0d9c1b30ede18ca930c70f0e2649829c7c2e700aa0c7a9c6c7eb11472244451538b83c20a4a9c4c03b01214e1e07c85870a6d4e1631c87c2a707020c21783d4a70301843f3c7e726ff22e43e2537d8c72220a425c86b10954dee030882d116e1f0a9bcc359067e382a9bbc1f51d054dd61f593739182214645a8850a5331cdc94c46738a6e1cfc33984b8a6e30b9c07a87f1105a04bc362831ea6df0d9c2e0536d8af6170a45ec24b04ba34123dcc8bd0f7221bc27c536b85361d1a9b4c4c10e894d9e17282fea6cb22dc4165363894a12dc1c7536184362ea29afc0f302111d1e39b87468cdf1cfc337535d85ca14fc1a582fea6b71f3c3f4466f8cde12e29acc1f50a8200cc08553578a7e0d3c2d353558d561d5a9a9c07d01214d4627882d30eed4d0e9a184f8a69f133c182838ea69b1cf427686ef0ee94d2e06982bb013a037a9a4c0d3057e01cc070531385664c4a34ac6a70d2a14da9a3c2a10bd21d2a9a2c4fb26870b649a0c87510ee206a3acc73d058e13ac3c687750b060a9426687590ba2026299dc4eb26754cfe39d84d10d3a1d6a99ec4c70bc64a6299dc73d0f1a4ce61638776a66f10a499ac7bb0fb94cce2698758a6630eec30b924a81331cec3ab87590cda155c29b40938126002c04c47b180760c4a3d7c0070f621eba198c05906614cbe39e86d30eea129c33c532d89f61d94995d28d10d91f5e45a87d686630bbc21d858906614ca61688778a64f154c18853258a820422204c2cd0ee50fee1fd840909714c8e2c08146a64303e42c0816502894c7e36885110b4d4c762a885c2a637133c1c953198d4a1cba98bc1e104614c5601d8094a6270a6c16c531180764c3e2068094a61b01f405c47798e7a1de2405c89110154c2e17680f7007a0082984c3cb097122962ac838b06311ed63da88a49cc3398c73084b8a60f4b3444253058ac200f418a530390d620a2966c8b90fcd1fbe2bf93008f6f1edc3f7406781b2019a0d7c1af03560a4a42ec89110b91f6696687d886570bbc195530185de0cb297cc2ef25f119c60ff855f0ce21ada978d2f10fb10eb61d692ff8f7a1f7a94fc55b0c191d1639b874490874a7c42152fd8ba218c297dc73d0292161c2c58778a5f3163419652f78b16051a97ac0f902914bce03e80b2907f20fc978c8c910d94bbe2678410a5db0bbc19852eba59e13ea974c2ef0b1a0cc2973c0f90b1a0522972c6150c914b8e2ee8648a5c30f2c20a47cf915a1f3a96fc8c9107d223e456888ea5bb133455e52db89960e3a96cc4cd05524b5e39d8758a5ab22e441152d38b1a051a429c8c910a51ef63de8842a5a322fc3fe52cfa52e21ba966c8c91175216643b88588f771eec42b52cb905221ac3f652c989a60e523b9c73d0ee54b1e41188b911094b1615b82c118ed1a06340829f0e914b0e2e8860aa583224c32452bf8b0618c295ec57d0b81172e28e86f48b93172428e85caa57714a42978630918f147428f86309127231c4648892882f02341868416a573192444bc7bd112d4ade94688baa56b1ce427186170ebd4ace11c828903694ac607d80fd05254a2e39c861725154abe39d82ab0c0e1d6a61dc29b053230ea956c2f105e612e2955c3c908514aa608a8192a54f0bbc2c2805906594a960f08170a5470a6c557417182e20a9c14952a1a52e205a3e0c7c110a610a243dc55d062d20763f28639916e1fc231bc6370a4e18e23dfc7bf1039201e3df88068f5b1eb443d851aa53f2264467529d834e233c401c899100520064648800a5370f2c20952998c921d2c44a9297917e22f2948c73925214a5640a929391921f62948c4e501a6185c161876501c24a3e46887e190ee1f82946c8c9118d4a2e15b84e30eca4a2616c9287918e232440a52858776135c27d52838c36192a6d4c377071913fe1dd83b31b5113f627f848f09f9) (ReplayFast.packedGroup 6 0x4fdaa0cc32d0dfe1c3c37c866d234d4c7e2b680f5025e1fec409888b11664c7aa0bc0cf1f99505620e831ea8270164197485790ae22d443154118a7a1c049d5540f8ba21da43185391865a16a42d2870f0a7214ec8d3939123555036444886b0f920182974c05b25d1502696393aaa7371f2c9cd85a4a8034e6c3e5482d80b220b21fcc3f909714f8e177805908760cba9efc4cf08250cb67e6940127c60cb28d0c153008e15dc38293de865b500419683330fde4682996c4d92659501e32b85c4911b22e444654038a920fa43455401a32a0cb4a00919f068a3f32a00cfcd232a0cb48d0833b2316441c9f6c55327d94fee3fd868b1026229a883c0c9220d4fb620293ec901b23244068274a7f3450c414c0c31f990cb6196882927c63f329f9c5b90a6d10c62bf843090534684414832ca7d7149c2e153cd8cda1bca414cfcd232a4f34020800927c2015c8be80c9220e054c9f582e700c21f1445c882310524d4a9f8c667116120a641493f0a7df14bc31a432d865a3f32969c0f925a54f7e36586670da24fe43fd532381f24c8a9b7c05526dd4f6e3718442a7a30bb418b53b98a3e18d29ccc4af095210f29c8d40723454dc610c812e916320cc45886d090531014203882923154dbe9f484450d9703d436548b78b9e17aa416c57f05de0d949dc463b8a5614b401045c785ce08849de93f5088b4f7c41944318aa618ea196d1a1086211141969399065a052c29c85810b8e033c8cf8365272120a62a491a6865b4f349f9832c8c3f1b4c29b454380924fa2244c16510510cb69fd919500920cb42c0857d22fa46a441693eb0c3e0182196d195091220b48d4804927d601843e4886b0ff20cb48be821b27e90cb6196853902ca4f42244c4892329144e32787f089134f34024832d0a72144c28793eb00c21f2c3e4881310d620d43fc831f083212248be93ef0cda150a244c5390912150e8d385492316500c9b744898cda502437c432da34615148c582ed091215fc1964489a34615148c5850f232a012424485810afa45f48d4882d27d60d9c03087c3116e4dc455644898092468c2a2918b0a86469c289850f0912467c9ec87cb102620d49f491a90cda144c28787cb0f92204c43588350ff20c7c9f78419083a50048be448980924fac1b3840300c21f2c4098835063e10642444431a3424f6c218540b86c617129fcc813116521f645c887d0a3522c643588b0905319742e1414781f2051a3dac7b5105122a645b88a8a7b74fec9c8539982a645f29c8d19502a64fe48be4431a3424fec2184eb581ea011c365c577272118ee1b185c08b9b0b940158300886318ec8d09195086245f42e686cb27991fc62e886348d9701249f5871f00c246a430fc7c9043621ac3fc93f48b9b4654832857901ea012417380610f8a1f2c3e488b9102621ac43e88350ff20c7c9fa812d032a1fc48d486cb0a36173430f91a51333193c2bd86348fe315e407a812d032a0b9ca064431a34210c4222d3f3279910c69e691a10b0203e431d8431042e1fc2218d19500924fac03087cb102620d43e288b910464e641738431235215d418f841927b510c69f5858101f2153c75a94090292266468d836723160c041eb8431234e0fa488380c32816450a218c66d280e1be437a844508620b443bb53ed85da4fb29ccd399232950362be93ef0a5e199428d861f234a193c31a53d1a806170a9ccc6ff00920b9c067919f27d601843e287cb0f921f0c45c881310d622dc43e88350ff24f448be80f50af24fd40969371042e46a42be93ef0cca146c30f91a52356193c9cc53d18092033c8cf93eb00c21f1445c88230b024fac37f82e70a9e500c9b7918b06020bfc1eb837b281a46a438291a723561d3c9e88608a81b502406180c92286441ca05c4372619502611693e0a80f19b4a02c74f0d5d500e32d91aaa8031be411691428c7746849fd863aa7ff05e4149432d86c60cb29bfd37f10454ff601593cea7f74f342bf82ef06ca0cb231dd1a32342465431d93cca7f34c849fbd1a5075242b29f6c03b27d94fd607a8579025d18ee02493eb00c21f2c409883505ce18ec8d48575063e10649ed93f38e4e46aa9edc04927d601843e288b910460b9c064910727b64fc61eb84050602462a31dc63b22fa4f842c080f9045a1fc60b281468c7701249f580610f9221ac3fc87cb102620d417380f50af21fc48d493bd025e450c10b863aa7d7008c015802727e118ee8d4857901ea0b9c75a87c50f961f2445c881310d621f441a87f9063e04bc09684190d96065405b851b0b9a173c8d2857b0c6a18ec32a82d309e21dd23f8c57901ea012438f87f122864fcc3e493eb10d6085c3fc812ea7e7018405e802300564fc6883918b080a0bb42a993ed86ce0c5a3f8c57901ea01249f88217025e4fb43f853f1886e032405c807d220d4fae2be857901ea0b9c3e287cb0f924fac45c881310d6195c43e88350ff246949f785cf0cca146a9f7c2e701ea15e4097831f042e106437c53eb8af203d417387c50f961f2445c881310d621f441a87f9063e04b420c819527d61be2416d195233e01248d493e9105a4fb645b87c327b14e663b4857901ea0b9c9cc86f70a5e1064319831f032a20cc9ef812ca7d714bc33286350a36173c8d253e985ce15d420d831ea64306c499053e78cce1b429e1d3c30ff5)) (q (ReplayFast.packedGroup 6 0x51c0a2811d1166046aa17c561023950b62b0811aa8574b3408554298cb249ea1cbc33306c2484c923864326a90e461c884a1072d502629f94092649463e8c7932488030b2c11943f988020fe2367c0530d9d509e3478536904f199c9e786d110ca209aa12c4f90faa21baa11c1e1041550862c58144a83f1034106541d83d24ccaa0dc1790a6d506635286a30631505e2068318a82b4b1c2d0541188d65042a09c6a5081d504622b8dd0a80b036c9fcc4f301e14fde2bd854f0c9e170a9fac54f0b854f9e1be935ca7c70f8c88053e18cae4db29ecc2cd05254aee95d86fca79b13343a953c98b0a4bb242bc05110ad4f1e336871507cd212e42585a8a783022c04253bf8a7a1c3c2d3532580624c925a3c5490f912cae5958b47013a3452595c0a1013e2caa9dec40527a14eee2a98314a7231c9c9c853b38afa1c5c9e6482f905e0c7a9d7c4cf274f10449cbc4af071d16ae42488248b5316ac28785a8a72b103443d48918e1222429c8c6610b913ace27880e880cf0de40334eb19d623acc25c52b385924aca9c1c37f26cd4dc63928414a31f4b1c9aa5189a31e465c1a59188a6b34d5429f8035110a4b543e4484b909622229aac53f0b494d1e2c2832ea67b11149a4533b8a161c9c245532586fe4d7297dc7330cda1cc28c7c33f066a463a8d0c55906293f362dc871f0e4a19e429b48c9873e22fe1ce90b2917306c42c38144916b1c6c33c48af8b1a0cba456c57f065d102e956840a9133162c9cb48918ada4eea440c737267921fe2b68fcc90ef03e497d487584364682244c54f091121ae17693c88b8f01542e3486985ce4ef20d9c659036503ce079932490cf1cdc9a3481f8e764d523acc7592675105e267841681bb034c06e40e181a603823a6c7370e99041e0798106821b03cc086410581e60412085c0f302150bf617282fc86070b9418140e381a6038a06fc0d301bd04c607a8130825303d4094431f85ce0c7a096c0f5025904ae07a812a8ec31ce43b047678e721d9a3b1c7390ec51d7e39c875e8d031cdc34047498e6e1d223a5c7370e951d9639c87648fc7207c3f1480f90ee203a41ec87710e9204e43b883c8f97204c3e5400790d6001a419c86b106520ee44c883a80f722d403d47d5917e1f523d9c8bf0f6520e645f8838902323244084865912222ba424c8ad10911f3645c87cc8a37220428d486390fe146a24dc86909352186431849a90bf219424d481190be126a407c86709351f56430849a84eb204413a47b3901e09d203dc7d500f5001e3d98006a6a314bc305534d8b0a08529a4c05527e9150e1a28542a67303dc9d353338e7e4e52084c54702114c9e1799382a63f13ac9d753058e764cca97bc4e526914b9e0ad93588f630bb43d852dd8e7a4ce2452c2ed11494abe1769326a54b132c96e408581ae021233cc73f0cf105ee07d817a8ee31cf43b847758e7a1dd23bbc73d0eed051607c8144828703e40a1411f81ee047a08ec0f70239046607b8118823703dc08d414181f20502189c2ed06250c6617683188bb71d042ed47578e761d5a3aac73b0ea91d4e39d8752865f0bbc19741ed81fa07b21eac2f307a903a606a80e88eb71cec3ad431585da0c52188c2ed06210cb602b832ca35716249f151a9859a4d328d3c73d26a1469602d92e6a3470bb4982519f89a64aba8cac289050608c2414c0210a560512180c34f060104be2b680f5105204ba8c5c2010525450e31f85a0a20f1c049f350ad8b0a4c02459c2c925491fee40987fa90af05544594835883202e2411c37907250f9e2c1941c87bb13b49944301806a4d5c96390ac85ff00d417387f30ff622e44098823106a0bfc180831f07ce0f7426e83750936215c2144fcd82aa1c243658829a6fa169a196c0f9045a4bda0a4c32d1f9a057c0a443178b124eca0a4cfcd065a05241a9918b05da0d6c8cf8347232a0ccc883840500760c5c28e8829228610d4a09517d80b64c02883d1071f99213e45f884ea15b0b9429f93c68d9f0b9ca0a41498292505c8cf440b8cde12e404183d487fb102c1fe41499f9a0524367843527c1222e07a819f02591f2617283008d9f3f343e486cf27b23f32367cfcd0d9e1f2602190ac8d9f0524177832d0f961f24409886b11161fe49fc80590d9e46a42b487090d964f048be858d065d1b3e196858927c6468c9e085670ada4694367917ca3470cb4a0c91ab042e08b48d2917d0ace233607a812e916703d42b69370829305248ca46cf836223320a4cfcd00920cb40a4917d1052450c3678437083246a4384821b263d1b3e0a4917d1f9a012445987c90d9e21ac8d487f90d9522ce7e6804927b11b3e07a832d0ad61f2c3e4881310d6222c3fc812f025a085c0ca86cf27ae16a48d1863d0c3646942c187f08d9f0cb437f870f2832469c2c191a50c364e442d28403277d05260a48fcd00920cb4414914300ae50148d48709282203e4196856b111622cc9fb93ab0b5205140a085110b0e085ca0d86cea3570cb437f870f234e46ac336941d8ed21bca0a4c32d0b2205a47e6804927f20524a08c8130f964f62a02d3f71199052602b80f9065a15ac44588b327ee23348d4870928224eac9eb85a9234e144429c853f2346462c201941d029214a48d587232809507631e821702721b3c3f8941b8c2e4692466c05701f208b446653f78362) (ReplayFast.packedGroup 6 0xe1aa45c3c9089e10a2a44c791290f1a7c3ab52c1856e185c27192c090a321441f7413b82764e8aa22c4df2889521615b8762a88f138ca235483853e1a0c3a4548190b210a29cdc2ab273551fe27282c3288d51f630c8764a8f7078410754598d3a5162a3cc4a9072551de2ac93d0a2e7139c8b9546fa5421d2aa36c6172581519e2099465895e0e4aa2cc2ab0f2213343ab481390260e12404c8090ec551561ba8384a73713349cd544d8b0e050aa25d28d0ec94e6e3ca939aa88f185c3b254458d821d8aa21c4e500e6038aa05c10f04194f3e1ba83aea73717f496b530f918a20f427a52f380b24bca960d2c10ec94aee97f83aea4ef160c95d52678b120852421c843075549663108764a45f4a5c34052138796103a908c4c50cfe1d228f7c5e915bd46ee42883eaa3430fdc25c517d8d9a1d8a8b9c2bd228f1b0c3b1513f918e43ce2bd85c4a11b16040a1502f900e211242cc85911a1204e40988c49ecf157c08c4f63881e2d1e01d91a09057101c30947ef81361aec119470d8aaa04621ecc073171d0e5e02c832a808b01141cb805500a63eda1cbc0451fbe01447dc4045808a011c024914685ff154ca0542758aa2154c90841f3806e512496593ce83cf13ac3ba419b87d22d1a0cbc21705fe233203dc7ef227e40bc87980430e1a484c01580610f8618e43e292cd25aa0b94a2c8087072e47bc07a8f631ece45cc13a8217046a08c40f388cd269204a404d81db03c2143c2b6922f032e066c3e4926707ae20b404a925900720f6484691bb00c6042c0f9807a84eb45f4a2c807d227e40bc87980430e1a484c01580610f8a4b54415922f00b202e421a9259279e49dc13a930f2736024a415c82b21e54e562b6946ea2e744fc81790f300861c34909802b00c21f0c31c839723de033c061925922e603949ca8217119a4d242b6922f105a499a9cad45900fa44fc81790f300861c34909802b00c21f0c9b2839723de02cc05b8059083248bc2bc831ea61f09d489f902f21e6010c3869213005601843e292cd28b207bc98742758e1a484ca2c854d0a7e46ec933816724e501ee13a807b0f5d4c3e0858209237544fe3869213288e40ba386c70d21191fbe1cb91ef02a640ba386d45900760e5c8f790f3205e1fbc93381570ada44fc9ca92770a7a4c3c92c835b0e1a51cca0085a6a61f1fbc9339459007644fc1cb91ef205e055c8798063004a010c202831306f64c3c3e2946500c14c3e817802500d31f34034513fa1e64c3c92c8361227d4c3e1cb91ef205e1fbc933856d21e6055c19994730f8618e402188cd046e222498753ef8a524fba987c39723de15b4817815728b200ec10c871322e6169c03e85410a7a46ec93b8209261d1fbe879913f28b20d8c9f69259205e1fbc02c80c522e550a640a82d8a77b1584a36539ba05e00ac1eb8407289a1f22939c0390abe082408e524786c24ef27b4c561007a0c62297c56b068e00a42a0939a872f0e5c817852f1ed2195c9234f69872e06c42c393b9072e06c42c3814b028a00247b48142a48f057c9334f69829640bc1cb8f691eca05648dd811b023a062c0c281e105260b3431b452f872e14bc933932100ae45f6a2291728a5f0e5c2c390f3205e14bc9238333068e45f49175247a05e51cc846452f872e06c42c390f30a5e46ec0b0814500b644fe917882b873e491a297c39728520e5c0d8902f0b0e150401487c5259a042c0f7944924ee4b9c89f882b245e016c1cb902f25da4c0431a852f0a3e512c203847b0d6920ae11b8889072e40bc1a3856b2756169437f87130c7a496431a84070a5e147c35a4397a4e6510c415926728ce0e5c8dd94770a82159ca2a85a4a8ef519c8469443205e222411b947321e551d611b946aa8e70094a38c04300c10e5e939882b24ce0e5ca2ac643248d0e5ea38925928aa08dc444946724e620ac933856728864d542d292130a7214f4923803d24ee0e74201922f072e4f42a38c0cf205d5156817945528ce40bc846802528860182a37c71326ad51b601e93d0a8d700940305469804a159c321939ba7360182a33c82b24ce40bca32c359248d518e01d9394a863058ca18544983ee5122a30c5510e421702415d273205e20ac19990f30752030c917917328af01643f7544f8a9a4d9a415d273105605948f7902f211a0094a21945121e520ae817882b289551262a5810a9057513c41591bb248e0ccc817908d004a515ca21927300c21f1496a944128ca484aa20c54d270520ae93994411056491a93dc61b025920aea309213289220ac2aa902f211a0094a2b944306fe01843e281cf25aa170c9b3854924f61c8493b5461905615549399461248e518ca32c363073a48baa31c1cf0b89518693994418afe5102a24c3332892513c92c545f86ee176aa2ec57f0b89516e0f082329057155408d803928b11f2e41587cb00c1516689f80c9205d515e8179455808643caa29c219175151462b98047033e01849c2812ca89f4e4493d5443a88649caa26c35124b1510ea21926721e60ea4917902f289a030c8b9544da05e20b4a25c0cf24b151268178357248d511e1a69246a88b030c817544382be40baa20d22f075243caa1fc363062950f62c68144a877014410c88cca87321444305437806e0ce40859307275550aea158884a86b127422054338aaa046aa18c5810aaa))) (q (q (ReplayFast.packedGroup 6 0x37e41b28e1302520d8c3f98e411c0504a60b1812d025215dc7138331043237d2763c57f0b824c0476380149c830d24720483182ce20c2720c03725aa4b34a278f2506f605f472045138746144c70f4ee39dce3c1478083491dc53b9e79b8eeb067a3b9a79bc337066a3c7275fc54d006e3afa792c0370a9a4d7a785c3a91e01005600b80149d8f12b4142828b09661b4c3ba94610cf13afe9b392cb26bd3ade25682850efe1dda3f3c7e701e539f698380f29cb74bac3a5416380ee39f40b18eab02c6052c3e780391d7e153c0c68ed70cba396c29393630c19396e2a7818d02323b5c32e85c30d3e4d8c30748318af6174432e854f04fa0a2c07b87cf031a00e400781190c16530410741438b0222e40d8801700ae4fdc0a14163829620c43e78ed700124d8c0b148319062396c0ac8eb69063153c0a5865d1d8e16042e186ff1cbe0ccc72d8e13095a12cc7858df500ae0cb499081471c4e387c10b856f1062106421e82ef06c6143c70180231e43209c71187211c5520c66f6858125da382420d93211c3e15bc37f8e09009e4fa441888651c561b4439086671c453c2e0a58ec70b0237b478592d3028638240d883a91c3d3c2e0a5809b0a9e197476385810b860a1414594e904653b1e0a58ec71d563bc601c87ce9daf00f43e74ec79be2396c7634ebf829609f41458eab041e06343864e7d9cfa01da75dce091bda0e7c7064e9d8ca63afa73ecebb1cfa3a7470b4ebb9cb6052c3e780391d7637c4763c0cd1c253aee0af80cf1e6d396e0a584b704fa12941458ec70ab61f3c0c68039007a04641c7820f1dae396c75d4ed78cba390439293ea9d773aec70b81551bf9396e25b84a51d8e052c3e7803d071e002445c81631da63b5c72d815f1e413b5e0af8f4e9cb70e8c0af8e5a9da738346f683a31c3d058e0c6855b0cba058c3074ec782963aac7638e9d1c2e153c32e858129ce170a763c14b1d56056473e854f0cba16042e187271d8d3aae7558df9029a37f23dac7b528053afe2c381b10fe13aae0ac81531d5539f60af8e7c9d77057c0a98ed29d3b056c0af8df89cfb385c0ac8eba9cbf19742c094f29c8319742a7860c9c3719742a7945c905b035c06c85310a66008240ec5830c691f3e0c6949a80ef01dc79247af8f9e1f1a28ac81d26bd01de03b8e408a1f035c06c80f900b60082194d38126bd01de03b8e5e84eb053c03040779c360ca403b802501ae09d4287814b02c20594a398ebf1e961f142a092d5259a042ca20944925ce07bc7788f5f262239f2287d4f9117101de76b815300ed0ca61d18f5a80ef0e8c7ad827528e64e1403b4275896e12941c9833306820d641a683571e163d2c7788f3b0aa650fc9578009268e195c23a843080ef018c0218ed707463d6c2878e9d01ea009425b84a507260a1414594730f8a4b54966839f1e16161410c88cd065214547a587af0cae01dc73e822f04ea3afc0b382ff17560dfc7784275896e12941c9944128923bc413a803b287d143e76b8025008653fc41694730f8a1f0c96a839f1e16143c31c88cd042e5402287c50f0ada15dc7a58f6523560d8c9c18ef0905b0d041ac83571e163d2c4168f3aaa03035c06a839f1e16016405954ff82a63b5aa7ec4e701c116ae2d59366a9f714ec0ab85a4a8d316849639324a87b05440a44f0f9ca20e8c1cf8f0e9cc3016ca1e4e5586b215040ae94688fff1ffc40c4e51896e12b425284b31caa39841ce8e50a2e7139c8b9928f269553e602b80c31d3953de704833f1c1953d62c287f0a7ef1744142828b0a9e4fdc9c386d7046553ce2a785c4a9e31b6c21e49998ba22662a77c77b0ead53b63f38104a9d71a3c33c54cf81aa03c275bc0cf1d6d4d6e9ad806a82c709f4145858102c6170c38694cf0d3e00e4107411f8072047a9bdc04926f6150aa74c71b1c55539e3938e2aa9cb53941a983591dcd5396706834b1c0514be024852ea9c719442c1940ea9c31dd4318408f8076023aa6fc049063d53762e8938686df0bb4177836ea9b715a438385a6a9b3035c06a8435016918ee06b80d90c752e5610d8b94a9af0e0c1a99366a9ab535478083571e0953561a083451e391f2e3e59366a9a7380c01e8df8a9a3136ca5c54cf81ae036408d80f70a460082a66c4750879207e26882a9103d17be2f785f90a6d532e27786e3015e1102a64c7410bae12e2a63c0a7015a0082a5dc5fb09a60f2c23983052976103c6d48694823f082408f54c585da0bc41c654c38bee17b429b54c18d2e1aa429b54bf89b2451c99584f8a97b0dcc1b5857f25d9451e15e9146a97716bc1908368a9730384a5bd2f109f146d69009011067648621f7c3c908a20fba8c1c29903053f4e7e991b502ae460a08fc55f023d52d616894b38db652c6276877490cf12fc9878866a95f17ec1c654a98c5652a2a56c3b5258152ae275878529530b443bb41a780e618840d35499a50e1d8a94ec4cd29311d9e310929d0ecd529e2c58142a94b130434054a3854a4b5aa50c16b0246068a460c16b00e6069a428c8511181527e30c949d8586139c3b2549b8ab6046a817c1a7205e0ebaa4cc79925ad525e263874aa92b20140d354938ab60462a48c6dd0ee920163f088048343048c0d0548f82d622ec46188010ffe225c0d1818102a2191a8a3c4d9228d060e0b58182a91b131c433438786ea) (ReplayFast.packedGroup 6 0x3fbaaa0c88f0bd554fe7c4815b1f2954f67ac815f1c5954ee2e1936d0afa1dcaa9cc57d0de954de1ea84b8aa6b13841618e3b014653e20fec1fd052554ce42783eeaa633fbc0ac9186aa5f45bc0619024aa5b078436e8230aa5718543bb5529a89a529c3b955278dba37e2a92c4df1ec9548e1678170a557114495555218dc602bc119551f89ce4d2aa8ecfdb02a240b2a86c1e1022e22cc39f950ca8cf133ca33551b84b2090c5d75519a71a1a2a43bc4f105a621daa8bc29b0e9154563778778aa27097412c8bf2aa230a64523550f8bfa1e3c6f8550d83c222cc16487410279542e7828210aa130a9c370820aaa0f18bc99455058ef61b7405d8756a9cb1a8c0898210905f469c311882ea307460c14c92d129c9540e9568098aa0317ec982525989c64962a7fc5bf0e6553ee72094f9a51e037a3f7ce410fde037aa16c0fd285918ae31591a6a9ef1274a3c54f58e8205d41494117854e045c351820c843f087c0d154e98cf60842a73c5e502d60602a72c81705b152562709494a9c31e0c35c54dda52a037aa6cc437090d051602b8144a8370b340f085bb0f0650ec35c86dd283646a431186271bf208c41198015270e007c05a54d384ba090c6995497a52a0b62a4ac2d9252a0382a41c5bf286551f640a946da5264bda9dcc51d277121de43b805701d134be144827b04192cc6697809f166151760f286788f6b1ed40cd544f841a083ca20c039023550fe44b8818a87b0ac416c4c3f8bca30faa1dc1e50d264cbaa1bc4c7156d0f7636d83dca85b078c010541b8d461caaa0bc4cf060a4c86990840ea81f4bdc15f9494a72b1bb49ca540b80124bb41b8540986ee0de40bd5403a562506c14953fd83ca0a4a06ec0a301b9475ea1e91d68033006405c53f79bf220748d353eb89e20b4c3bc53a38c5e14da9cac6e70a6d4e160ba945ea70718b4a2f537b8f7e0b6299cc2cb052537d63f18df4a66f0b3c0da532d8146138406f5321895e0e32988c5e3292d4c1e1838562827b14dc314813d04614bae0f08f5a8dc30a240c946298dae1b8429b440183c21002312c6250c5214da94ec73926591a1619c8684888b15e422252618ada53ea923c34526f5463e2a69436a2fb0cfca0451438696463a7b2c2c128f937f626a8dfc8adf159c2b741298a7a04a27afc15527293d6e153940a8a5f05742974f4f805e5102720c4e71c8138ee15e8e3a9be30aa46f84f4b806e513a72fc1651cbd3cee262948285ff15fc17f4f3786a24ff20cdc035033521a601d9246862f0bbc18b44898b021222029c05310d13c8638492608c77157431d4f05807a50b2780c2a5253922be02d88ae9dd700f499c4ec785864a4c9468ec69dcf51fc769d32b25093b1e2738e4101be1aec04d84409d7712fc1e084fa9d6713641dd946c9c830b0c3b14e3d82664e8a71dc4df22f9389e27582cd0ee9388e265850c9c3f136427c4e098776382270bc62b1c271e0c8d347619c7a38ec25c4499a66e037a10fd28d0eca1d8424c821f10193836270809f01bd382622b84fc9c0713e499587629bfb112c9554df989e20b4c3ba4df586ea130c24d4df18d3e1d526f6c29b242137a6303930490bf0b443158772906310843ea461f8db2187a417c2d309e2469c3ba86270c3d1c1e1698eb287170e241c584b88d0f155ca6e46858ad600ac29f86852756119422d882f0f911a16015888511064b549b287c908a2537a134c26904ce217a31dc03b282d15be29d9142888b1b3c222943a8a27194ca7a44b38ba20d962c28630851f4bd40dd8146825315a438085a6805b01dc016865f1c55036623d8730805b38340168e09073e37b2016c02d0252161470f8285095a16243bc8e270b1a37f4147828b00b237b40da8df50472067c11080d8825300b42c28e1f0b12389c2c68dfd0aca04a470b81630c760d94a6c8e130e0e37b40cf804d025a18e4441935729a6150470686430b450d960168585050a12b42c487791c4e16341458df5047237b46fe82211c3e0a3c142819f036a036663a861718dd00b60168ed2812f0c141b9402d805a15bc0948e1706ca389c2b480770ba2058c04b85570e9e182c0c685131bf24b342a088850e12169a04bce0d005a04a470b83651c4e15a403b85d102c6035c14584b301b2388c33c87010a7a199c2d38885259a227c289868510620bb42ac80150a6e1834305930b001a0c143a18df90d0e07bc0fd80971be120c670b8e270ad21c0429e85a7110a4b544188e0c8d0b04a470b83651c4e15a47118701005a058c29e85a7110a4b34289889f25aa199c259828b0cf201dc2e886851063380c9928de88d0b0bb42ac85370c1600343a1947707ae1a12016c56f06ca389c03b85d10252385c142828b09660ccca7b82ef1bda3834a7283550ab2384c6f480630e1200b433c80150a6e4e1c197800d1bfa10d4a3b8df5047211d41108994805b01dc6f485590e9e518c30586091be205f4289837b005a4d6a2b7c36500ee1744256828529c1144e0948e1702c601dc0be818d1bd237e401780f28a1f086409743659c56503c03b41438d3a1d5a094cebb00ee1974177857f0252059472f814300b6143c24482ff028e0ccc1b28e1f25da008c37f8e03042e1b8c70984191c4e15bc79041299bfa15fc03b865d0a9e058c7068ded009a0e8c2898e1f032a174431888311d8e)) (q (ReplayFast.packedGroup 6 0x115c628565d841a518c105565b85421d22b2cc4c11249595ea468a3cacab162437e482981f220a2b29c909124a19fc48f56518aba0c62b27c2b51c19593602b93a0ac970b54149432f80b20cbab01d60309f559262c68536ac8f11ac2348d96ac8b0cb421e51d582ba053c8ea562bac523fd4b15901aac8714741975641895e1284209563f85521d6ab1ec4d91c3e0adca25d44b10d958ee26c9484ac730a0413b820cac6f0794999407f80fe0242b1ac48106e158ce1b682ed060e14dab18c2b7253958be00581e30116565a9e0c3cf2781582e0f2960aac5b0d4c8ff533981aa4ce2b14d62924120cec910562b86724002b14c34706a647da649c4bf097a324a4eec4c1097a2772ab5c29b2ad5589e9de8390ac4b295c2338a62ac470d440f947b1a3460c443d8855d042158862a88555041920262a993d0844720241115295a52a5602b0fc2991495587615b9342ac3711845644d5d88c2115c6ae4db988c2115c6dc5619897e12f45595617855253043ad4e0389b2380ab0ac21b0e122ecab09c1e3051a0794a9b5611857e52da9e0c1e32781583e15a82d8ac1b130425f8abcac171a6499951a188d6115c2348d8687ff0ffc8d05609808e3952b03c4c1097a2b1aa5cd217246e0d1c807425b8ab20c42122d4b904b62be41228aeaac0b0a6414d8a4cac074bc406f54b789b652dc06f555fa72a1de29ecc73d03c24f628c0d18102be0554aaf5181a30205340ac955ea30346040a98fd0a35b46b4b01815102ba3f8ab01cfcf02ae45fa8d6d1ad2036053c8ef560188d611a45e74d8188d611842348d80abff130425f8b5a9ab7130425f8d5aabfb14a428e86aeabf711acafd52a185364a84a8b55fb88c22d8aafcc4db056a57de27d92f101c1096e12d8241166957d615f94d0a9732bb45a18249165136de26d82b52971359e41e84fc8d43115c23584611b6d006622b846b1acd004600880188d231a44350550385a6540a0c1c1830ffa3d92ae3c4d12b8d57ce15f8e0cabe33c14a498390ab9f094c5f84163894a573c0b152b78fb238325b4d2b70e952cc65b48b30abdf153c96146b18abe1ac2ae0c2d32a4e52cc05c4081844e0202a9dc5552a7554fea9f815f2b8157b6301869b0ea93d9e7b394930ea5540e06a873d2562540a040c0810cea07b2af5c151202157a627793caabcf3d9ca4987549adb0a940a14cf985ae35b412e8cf8abcb1b541e8843c8ce7162433955e381120fba14ec16b053a1eca959c09b256555be161956f288954ce70684c3011254cc3ed54fba52e4c426d2c2c902660b0c2738e3d29f608c262bc4950e95315661f8da718ae179c6ec4c3f98aa178c61f4c559b4a31526f4c2ab1bd157861558292abbf156c30455d58db65752aeec6dd0ef10f4e1e98678abb71cfc0f58292abb314b42998630812f16fc2408096abaf1a748cf4273853e4c42136c6e30e61050e268814283b709cc0ed826c9bb7575c6ed8cacabaf188430b8ca8abab11d49e555d385620adc69b55d18c3e573626995cc9adb093c12b8d6cab9f1774a5155cd8c02572e34d8752aa2b0b34a8a542789a64c143ab85f10c02509aae4c57f0a6d376e30d8ddaab8f1a743a955c58ef6549aab1c2cb2ac5570e16686dd0f0e1dd28cac7832a4d0f361e783cd03d909b61188121034506ae0f48691266506a60d59194834b06a413681a4ab83056485855bf8cf61cb2996c2bb265956f636c85c4a85f0af4a23403d807a50baaddc5510d611a8635085368d1b12a41c746898d1a144434455b9856e511a0c0c29903014e8e31693a2ab6f02ac38355b580120242ad9c2a92aee1d6aad8d3532b2d56be154800f298256b61078039041956ae27382c301bd56a615486ab09a21d6aa7ec2c329f94bbe186808d25dd342ead494d31a1556a6a69824b1ad9546ea8d8d0b048e2ef2ad3c4a701d13fbe0aa8feeab4b033c8184da58bd23692ad1c32106e156860bb8066ab3f225c3ef559d85364a2a5b4c0a1013a2da209dc0ab0275566e2ab860aab3313b43bc5597841655f408d55958ab6182a9ffc74127fd564e1e584732b23133c182840eab1f153c2e1958d8a4e182aac5c0ab014a00829fec73f27f953be154869f29dd4c2626793089b6711946d9550389a64c142f89502ab13026c38355878cda172c357558590b21092ac1d2872b030a6416c557f8cf6021c1f75521859654823f7c4e705864a4c94687eea9230b34a48557d8416157c107557b80b202e299cc1e1267155e60b59560aa9b1384228954c8e9b131c2f1874caaef08342ad944e8ecf138c3b3557585424842ab9d409052555c626985fb0eb555be46887e11c1955b62ad92c2843f0b04400821eaad70adc16c52598582496294dc475253555a627780e8aacf1b7411955658b761cca950d2a105b1558e27780af01d1558630d940e889f1b141e4844f014610a2aafcfc702b63f92aaec6270ee5104625884a30821556e27892acaa8715ecaa1449989c21262aacc0471199540e39d8df9234e13c42c19502aa27544c5de825f1ad9555e29585310c6134ce1238d32aaab161c31955538b02170aa7dc6bb013653eaaa8c67b0419553e1e886d50d265172aa6c3c90931552e19693eaa9f30b0c27394f92939552619c8ffeaa8f07841175373a6e61d12aa2d36d0b86550e2be87789a67097c699551daa3a) (q (ReplayFast.packedGroup 6 0x1c7c2db823d2d2a0c0e5bb823d08a6154c2a785550a721c5c38d86ff0606033c5cf903b1fb600dc1f081f70d1251225cfc71b0aa6033c7fe4303860640c41a892148607033c2f285e31fb640ec7fe83e11e4a00dc1814b77847a16e42a985550b6e15f438f871b23262de41a883372b9e3f6c371814d2a62403402d814685f300dc086423d85f216dc549823d08a616e42a9854f0b6e1c5c38f871b186a2f44ae394372b9a2f1c5bb8b9f178930d638d871f0e2e16dc2a785530b72114c11e824d186a37c412c8bd0986b337cae394372b9a33546098cd3173f179c61f423d88a60be42dc854f0b6a15542db87170e3e1c6c5cf823d186a30dc5cc8241197530de61a871b0e3e1c5c2db85550b6a153c2dc82f908a62e7c11e8c3704762ea261bc4530e361c7c38b85b70aaa16d42a785b905f22e7c126823c986b114c38d871f0e2e16dc2aa85b50a9e16e417c8b9f047a1aec37186dd186a30dc1268bd2986f1aec38d87170b6e15542a785b908a61c7c2da82f9173e08f437186dd186a30dc1268bc8986f1c6c38f87170b6e15542da854f0b720be42298b9f047a1aec5574c3599c22abc66b423d998a08f436e8d51118e185c8df81f724f908f65da8cc5047a34125cfcb9f186a34141238bb4986b2ed437181e11a8e045c1068c25186a179492d9231237a10741969174973f090c12c86bb17521b8c36e8bc9155e2f4a5c0d683186d2abe15b84df293255aa229c2f90b7216d42db8453179a09646a544538e361c7c38b85b50aa616e417c8aaf241e114c12c8d3488a72efc2298beb0dc6090c5d84453889a114c9c68bf0955f2abc38d871f0b6e118cb4b4aaf8b72154c2da87170e3e2abc1a4833719ee1c6c38f85b50b720be469a82411b3a1c6c38b85b70aaa2e7c37181e1041a30d490f4aaf8e361c7c38b85b70aaa16d42a785530b720be46728aaf173e34d429c82431b3a078408b82591702496c2f492ca9b3b09645d84d35977e017c1238d0d0dc6359422c902499ef4e342348bf0973f16d42dc82f919ee332c12c8b9e99ef094c2dc85b505f2093c5df4ce59be2571ca1b95cd0ea613346728d6b1aae332c6168d4b177e358417b810108ba4632672caab145e093467b8ce92d1a33a417b8ce4986b09dc13c91ab115e08ba557c2f90b7216d46b9825917f50be62a9854f0b6a15542db87170e3e1c6c17c8c35155d31560a68fe0955f5a1c557968718aa34d407783911b3a0f0c1df8da69b3b05240ac900e9a6b5a1c077846908b2373c37182471a693156b4380ef1bb211a4b4380ef1bb231546e293211b560ef402f900e98ab5a1c0778dd908ba017c7fa82f7072236aa61ac2f90aa6155438b871f0e3630d45bc919307c240ec0ac91c0986b47c461a82f90aa6153c2da85550b6e1c5c38f871b16f2072c62a8d9d1afe4f742348dbc98ab072cb4393212d1603bc62a568bad162de28c9d1931ff95a2e2348aaaab9f573cb44c14d1fb5573ea988ffd115e0cdc8065303837e05ea93cc4af0942103a6cecc4b0bd23672931c4c9081e313e253850c987f5a3c93c4c39ab9e33da61ac2f90a9e155438d93030e361c7c61f87170b6e153c2a992630bca072c9ee8c4f1872115c2308c372d1230d2adac4cf081d313e234846308b23124b448c4ea32705648c94c3fa4c616d42db91f101de17942f18c3f039611a46194c3f839630fa8f8c2f90a9e155438d9302a37b46f40a691f0a60740c40ac91bca4c70be42aa871f0e362de68d9815920490be62dc85530a9e16d42aa85b70e2e1c7c38d968b16f24f7417c5213802656d25bec0c7201a46ac7e242f98e361c7c38b85b70aaa16d42a785530b725a2c5bc853905f2498cb4885e526061184b4885e52606072c5bb8b7b08a6133c9098b7ca607072c5bf526386f6483c93192cb241e1a0c8d9837b006e042c3f693031e965a5e812969586765a4e0619227235645ba17cc71b0e3e1c5c2db85550b6a153c2a985b92d162de416b85390dfe2f345f884c12d26483cb4a8be305f246cc931868328921fac40582612d0a03ac57b5695979a2fc4b49920f06f60f5c965d1b324c600dca248303a5960c0ab49c45d08a62f8cb448bea96f303bcb498bcd17e211a4b498b7924b617a40e58b80ad272de42f1925b0bc65a4693c91bd242a07cc19b92312356031c8ba4b79978a2f642348bdb24b617940e58b78ad1f496c1f09214ad1b1174907538d97c61164264840f07962faa344d38d0d115a2e2dc87170a9e1c6cb455321899e4c82b45d68714654f7626593dd0a195a262679212ad0f0a943aa5685813a0aeca5b568385361794a379580ad031a7cb1f567f8776185c942967d8c92225c439567b8bf659b2ae8c77b2b8e37e42f895d0acf311ac27e56778bf61df43a95675854a1e5ca804d6d8f2635b2b39c2d10ee559c62bf8214acdf4cac27e566d8f1e571ab35c5b106d1517e2f8945e8d4f1804353875aacd30b0ca2252bb80e64aeab33c7812351115626a845509f157b6039956090a33cec3418850889f1384227468580921a12a1bc2ab2bd9037615d80dca70705e49c143d3898250da0f5c1eb07a5209e38188269f9b16cc7e64e5b8982396a6a2c46908c23512aedc0d72bb5599625e944aacc71b8c21e544b89b2512c27c5661886a0cbaa9acbc3174e54d4576565f9fea0d2c80d4c5188d6) (ReplayFast.packedGroup 6 0x385430e887d06ca34ec70e8767110618e4310812a90fb072408f80cd1be51876714859102961cf4712872f0a7a199c69c89971a7e168c0de888518e2187443e486984fe0a3443483611be64ef42018e25041e07e477581c9197d0676637819d1e1a0d9432f8f1a833b31bc0ce856105da1d0425a82910956128c07b86731d263a640ea83649d333b6403d8f3d008e0d6c4484e9384fe0a344348361277a100c1078eeb031a31d2637c14b033a0114749805918de47c4255856101ee0bb42518741096a0a44339853b0aca3a547488e97819e3b4274ac0cf1e853a4e29d814b033a47c42b280451d9a011c7488f151d26220c31c88cd042e3a540678f069d2b1cf421b93210ded3a4e8f885650a763a4478a85831e2249843b3833306b61c3c9de8f0708063c4a748c70927863ad20ced1f105ea18f41b28df71d9a3c34023853b0c7e3c442c18f1510fe0ccc1ad93bd033a10140648e729bef47c42b082ed0e8212d414884ab094603dc33985851bee3dbc31f807a9bef47c42c282f51bee3d7476d853b008e21fc1ad819d10d203247404df78c7e033c79e886918eb032473f4c6f886a0d841954c699922185c64648658e7a555a10cc0250a76535a028c38326cd01160b3804500a20864abc450f88061aba10cc04500a2086463a850f06ca1c242b4805102963ad431c88830ece1442287c70900a2052c31e850f0b520ccc1ac83531dd24ef40618c688a1f220c31c8eb518e9086602280510296143c10c85c79db6196477042198432011c448835901863a5a287c21906ca143c29d851181863a7a287c7090ad2168c44186390a1e3ad42888eda8a1f31d4023887e84331c242b4863d06ca143c76c8e911db614ec28885a711064d9402982188a230d1c10cc2191d99143e31e83650e1215a402386cb0c72220c0618ea11d3e4f5c1a382191d290d963a0873b0a1d08663a0873d06c906767838eed1e7e16148f8405182ce052c70c8dff1bee1c2410c805110ae38842c28e0b0b8e06741a18e1480a3052c9e2863911061fdc432805104361c242b688910b460ccc288853f0a7a1b447028e25083e4ef42018e1490af1d0439d863d0c7e3874287c18d2b2908660a593c50c72220c2b687410e7e1cf407b91f11c0a14fc81d85a31c1618f417785370ab6387431f86311c4101160b3828d050e08bc0a5873f0e7a011410c8e191bfe37dc714856d10ae162431c91f10dfa1bd44418e0508661bfc9ab8e14843331d410c858918dd086602382ef0e821cfc39e80f723e214dc29c855f043255e428786fd08663a4a287cea51eea1c3c2874e938ada011c39f84ab0e7a12c422086f50dfe143c2d38e931d463a649e98884aaf3030c74d53d3a5aa3cda10cc73f0e7a08647aa8eef0dfa0d442198f3884331cfc39e835b06a63bdc776819988661bf2022c167051a0a1c117814b033247c4022919329120864736c34706a63b9210cc19d1c150116022873f0e7a39b49e98e191bfe38a470282190dea14fc37f812ea7a7030c736c73f0e7a3a6c7528e951d26470437e86f508321bfc18f93d3207506660cc8dff18eb030c74841998332160c7148c6f81863a920ccc04502ce0a34143822f0b1e066410c8e951d420e7474b4c69819e032474c84051cd906662b28167029612ac25888cd0ff220cc0cc8419087e31a474a80c31c1531a618f8333033a0d1c74d9193017e4ef4222c4051cf506761998e191bee0ce405f8e051be610149de4199829615944668639110614740b387410e761cf437b86ff088a06740cc81b7037a182c0618e191c4238743b3c53b0c7e168a222c56502963c2422293bf1e361c5478944459c160d6c9908f0683331cf437b86ff0296159446686391106059c0ce81990c7a11140618e19067e383a222c14b0b52030c70c419d9bee3a6c1a393bf1d521c5475141998e7a1bdc0cc8333088a06746378c750c2e3cfc38e8f72833b1cf43b38d3b0c3606723b3c621033906666348199033b030c71041998e7a1bdc0cf8199033a1d9c69895791a3d31a639e86f718d231b4abcc41d2af21c74ae7cf39068e3852abccf59068e38b2aafcf1b2a633bfc19d8e2ca9331cec39e850b0f4152269ee8e151e0e0cec77653dda7ba38141a28ee4a7bb0cdc1a88e0aa72f101c35748698ac221a29c7c7091ef14e3621a8396a6431c7478d52cb8b1210ec37e527d9d9e015478152318e3a3d628f8c7410e7e03dc17685610a6d47062b5856d1d99464e7848eef067638622d5c37d0a8a16ac1e2518d878245d62f18e5aa07714fc19c93aa9bb30f842a4868a9b9f15b42d34dc583f21ed26dec4cf272e10526d3c6192539367615a84db268934d6039957899ef0a842f28e5a99cb136c26095f699ab0b24aaf423d8b9208f42be85c4987f0aa42669488986f00ac2a287c8821b00cc2a5810c82e30a9c0b894f50c6930d610b93488d1330d461b8689244d30de1a28357243d30d68129019067a40325cfcb9f204a03347da4b9f819e032489c4b7daa62054cb44445388a6487c8fe8349244d2dde38d871f16ee0ccc5be969320492df6199871b0e3e2ddc067871b16f92dde5bb833d068a40625bbd0250d130d0491e445388a6483c19a923c88a70c6c19e845284eb00a413a45798af24e3a229d207066e487a181c5530e3e1c6c181920f0e361c7c18190250e36))))) (q (q (q (ReplayFast.packedGroup 6 0x383c1aa8e14833b162421986f2825714fc1a985cc822714f47964111a58e373a022c287051a0114095819d02ce3b5408981c5046209847848111088a12d4251818d072a146e1c991a2872b0d840e9411185de07147aa821b0e8212d439f84a30e7a03dc7778445039204440c681b70a6e3d341ca8e3f0b0a0e0c6358f511a4e186469244458b4601f408f872f086a55ea130c14b0256059c76a819d022607147aa8eb50ff208dc023831b04c23bbc015844484c3059c095819d1daa044c0e28f5502963ad43fc88330a863ce418d873d23e2163c28d8261036e18da130cf551d6a1fdc405821b0dfe1cec39e8eeb03de098406482d71cf6047c395850b0f4d146e0e486590e56047c2d143658ca60d920e2c0cf24623ce2089c167033a04ac022814b0e821cfc39e80f710ae47c477782e502260bbc29b85390ab6157c0888f4d1ea6071421d86f2838b3b5407a82870e760a341188f550aee086c75a87050cce1fec69e8c210bc2146a089c1670256215c8f88eef1daa06740a582870e760a347849193043208c47aa81c504363ad42ad855f02261fcc7a68f5325aa1c1461b8d3d0d06330210cc73f0e7a1bcc37a8419042e086242bc12b02ce14740e285890b061ac67848f51073a3c8a222cf09029601841999193068a03249de84451e71074e0678f38838b04ac0b38ed5033a0a1c39e828d04623d5410d81c503a606f47ac86590df63c8c7a886b11a7e188463846b18e7e1cec382870b1ea63ce4357847d080622f41a68eee838b1cfc39d83651e9a07143828f530d6208242d1c0c91cf5071639d873d1a7234f42f28c211eb207143d1440d8d823de210cd33d0af1067609581671c31066e21b86f2832f1d0439f82ef2b9104ae022812b032e37fc702819b009a37ba0cdc19b1c1615b40a5873f0e7a067444186390d9623347148217259506760cd8e0b00b214fc2b6814b1ebe385421a819d1c521c2443f85a30666215c9a38e20833b1cfc39e858923561bcc19986ff0b4d066e29f856d0296015419c887f1c52066c7af9355277e385442b8e251c5a10dc9e38e20833714fc19c805510fe38a42b6873d110618e49b2812d119a0c7c0ca821708324f540ce41978256052c0cb819b00920d1c10c802b07cf503481d4219868e01242b58ecb04323bdc20683e70b5110361a380490ad61cf4441863926ca04b4466831f032a085c20c93d51dea0ea472742199d6a4df4206419b832e04ac022814b01ee066c765804704323ad431c8883081a0d64774440d8ada22441f3d3d70c7a0d9477942199dca1cfc39e8ef710d210ec2c491ab0a721bf41998217025d066e0cb8045029614fc1a983e7081a066c96a88850b4e373c8e083311dbd066e0a58045032e0f9c2068353043233ec6378edd033639c2637c3530a7e1cfc39e8047025e085c0648cbf1ce610dcb2a42198a7e00ac1a9936706f617341eb814b008a065c1f3840d0e821cec07b803900fa31bc02380cf025e085c04a8113021e184463a8f0d043238da63ac741096a0a4425584a305de55ec33984351e8531be03e80390e8212d414884ab094603dc7668edf05de19cc0898094881b0d4c29f8287051a1aec2b482310b4e221444192d50c723ad47668edd00b23cdc0cd8ed11ce210d498643e786a614fc0a5873f0e76157c1f385690b4e221444192d50c72173475a83d70d6e082463a43e78abe0d4c29f8741096a1cfc14884ab09461cec07b83e705de14dc33985650b4e221496a85cd19f60f5c10486b687cf0d4c29f873f0e763b3478a8dcf110a4b542e680cf07ae31bc7834197825601140a5873f0e761cf407b86ff0e261c2438783e70abe1abc35883d704121044206819710d20d4c2e688210c7233ec21b86f70de6085c2b285892ab23b3267dc0c91d0921a63a084b5052212ac2518ef71dca18761778672881b14fc29d8eff1de6197c1b24197808a04ac37f87130e121c3c1f3873f0e761ac4104855f0d5e31d41a3804908221c2438986ff0296065c20681d30a161bea0cbc56b0dfe026c39a873d271e3bfc7468de7086e065c37b440d88221bfca4c43e78e7e1cf47a08f751eee10dc1f386f31eda1624789839d1e5904ae30e8869081a04ac389870f1e8104ae095861d10d210340a58e9719fa33ec29e8d3b819e3d0267dc3471b9e2224067823728e63962206ccbf081a33ea67ec61d10d212d425584a30962033c3b04cfb8ac21cfc39d86b7041232fe06780c91cf121a609588691d9e0e7c7264c75819239c2434c12b23e221a42c1899698df1c64357499790fa3cac1d48e5690fb0e7c1ce8e6290d304ac30e834700920c6c8f885650b22052c39e858f10d221f47ba93bf110618e4096819503aa18da43ec5610e7e1cec20186af0e463de2434c34700921cf443f88910a7614f431e83650c6e3d840db811f18e918760958561008a1cfc39d8dff10d2187420186af0e4638b230ec05523e2052c13f828d1c4a14f4387861d277a0f5c2028df3041e07e477581c9038a21f471486cb0cce4fea43ec73b0e7a1aec2c184371c42215c67d8ccb19fa2abc678461d80aa0ccc43f861c90d347c40a58e1506864dbc30ece290b06067671083a91bdd04ae8f885650ac20bb40a58741096a0a44255828709461cf414680f7033a37fc70580f50ce616141188e291c421c2410d885710d2) (ReplayFast.packedGroup 6 0x12045ee4c35808a044c39a8261076630d45e7847f179530d6240847d17e51cd62398471178a0ecc5e542618226011439e8261072a1cd45e4847d07662fa239ac73d0d822f4c23e83b317ed0e565f086c117ad09862af87410e76098417ec18d0c21098639e8f4d276601ea10cc3d70e821cec39e856b26b218f43048f6b0e4604ae17187a2823b1fe4089804509461cf4258811d24e608641eb840f072a04ac018837f178a25645f082fd090211cc23e882125aa2f745eb8bd90c7222143608735186a09842b583bb228530d63a0873f0e7603dc2aa85370afa16bc304807a8e6b044c4ae873504c31cf47aa82610dee30d476a412b872a011408e92730962128c10c840f0ff204aa61bc37d06da2f124aec56b0c8a4d52095c04524e6391c4ae83d7022637ac0958e3e92bb0fbc39ac555022601143a0873f0e761cf407b837d178a25645f0848108e611f429b8bdd17ae15f42d786c10f423de21cac045023a49cc25884a30432103c3fc811301ee0e547918555186e3c9c39a83831c711cd63a0873f0e761cf45e28959090211f429b8f3507cf16bc3d04395823a08641eb804524e63cb40898e0f025704ac1ca4219808a047493987f90636044c39d82191e5a383c024802b1c721cd4791836d178e2f4433f83e68e6b01149398f2d02261d0439f873b01ee155461b8f270706257439a4c378aaa30863a0873b05f618224aecbdf12b22f5429b867f0b622f7239ac73b178e2f441f0867f1e3e2f3c3938f3480a300c402842fb8cb63cd210cc11d0ff208641be837f05f60fbe2aa87410e76390c304864f073a391217dc37f008a49cc089839b178e0bec7238e3f1bd61c3c02483e687370c6c1b642198ff201145ea87f9008a256439d8bdf02262f1418d87410e7e03dc10c867f17ba0db42aa85ea8433047402287f90e762f7c262811324e61d0439a8de504323d4c2b5839b1ec2156c3048e470c7a450a1cdc53f0ad619142d2888511064b549b293e700020e6c1cc831f079250e41f74219808a25643a0873f050e0a3407b85550a6e16042be82311dba3dd410d8baa823b047473b8c210ff2044c02284a309621054208855f12ba086473d4c2186fe38ba4aec7250e7a2f145ee8be108e62f5c9d986c11d0908663a0873b0ad638bc8a1863d0c8a182473f411d8ff239dc4ae82191cf21cfc39d811d0d5e1c8c746411d9cee0c6c08980450e821cfc13f873b051a03dc741820f117a0474007853706da0e742bd8e8092bb011413f84a30e760a34258855b0abe55f473f8e83082a0df45ea8bdf0d062e6a10cc31b0226011413f873b051a03dc22484110432157c2aa957d1d060da445e421988920c6c3a0873f095612c410c843d1d0a106c385895d17922fb4419d66b0a6d0866610844908220c6c3a0873f095612c461b843f065a39c410c85791cf620cc4448f5e84331d0439f857d0a6e08644ad871707c23a0a61bc95d179214dc2be83689843112420c8e770e821cfc39e839d1d02160c29b86f30c62254c1b7c5bb06dd21a62af8868917b2f445e386831731228676a86bb050e0a34118815304362ec244ec7410e7a06c4aaa489182ae3b82446c2e30f4d21fe0a98eb490d3011439f873b24e6104435748578c3618846ca47fb8f4238b22f5c5b10a6d044e19985eb2346044c3fd834106763ba23fdce0f066a3812089c3330bd6468c0898e0b1dca0d3478145eb866617ac9de87f9896a128c1c745eb82261feca4485eb008a0ccc3fc85c90e4e557a3fdc7fb0bd6044c9f6880b9016382c78183571e0d1fee2f58333008a1fec3fc85c89017202c707833d1c29202e1a083451e3d1fe602284b509461fe4782838e8ff717ac0898045094612c43fd803d26e252223fdc27f051a1a9410747f9896a128c2ff83928bd717ac08987f79c323c241a08f228ecf39b470583391c0917ae0898517a6f2383c1a38f028227145c3fb81970666044c7778597a346165602284b509463b5c1c941138fee0ccc1ac835b0226165c2ca81570bd64be476545eb81ee15842c78ece8b2f067438484ab05de03dc2518741096a0a442b086731e5d067637f873f0e7a3bb4384819d1ded165677491f10b0a3cac8f88565008a165c3b385948b2f468c1bd80451e0a05f4442888d0b2e173c31f85ea8b2f01142caced71e4d044e3fb82ef06661d0425a82910956128c07b85390b2e16542c786731d9e3ba40228287051a00f49de81130d4a100c1188f430a33086c5d945178fee065c19980451c323814782803d23464ef428b85970a7614f42c985951c3a38942ff86a517f1145e3fb8e0523e2161471084ab05de03dc2518741096a0a442b086731c520ccc9de83d723460dec022803d03de3c140be81971c321fec28b85191c1e0d543218e1508063894380868b1142223c2f587f88ff703dc3fb8e050ac2163c6ff91f10b0a388425582ef09461d0425a82910ce638a40cb8e191c1e03d419993bd07ae47c42b28045007a07bc1aa8e150806389438086670d1622743d685cf0ff33b5c70e47f78fee0d2c1a98e0e8fef065c3fb8e18832f03dc2aa81968fef0d3479141998e7e1cf42c481988bc3199c6e245cd80564f9a2c7c7410e7e0bbcb24404582c201122a1c437088904ae963812a888b1cfc39e858b045a1bf2130c73f0e7a09821cac56b277d09862c586f2838b)) (q (ReplayFast.packedGroup 6 0x393a10cc5cd10424b54454888504323db41d18e64843308641d18f6f0ad2441a10cce631cce1c042b74199806a065c07a80f70332067417787410e7e1cf42c28537118e19647ac419d9cba0e8c7a8419982520bec07a81130c8a0864765856d02ae011c93088830c7223341ca8217006a065c3fc8113008a1cf45e28be106e611240cc819d1dee2f74366847b17ad086617d815f02260bec09480f50c8a173496a888524c20df43fc804517b64d542b385c6825303d409483651de60dfc72141298ff204a410c8ef2825300d40cb87f9025208647a6412985f600ac01a819701ea0bf41b987f9008a1cf49ae882125aa18e444283e717c20d9429f83e7006a0bec08981291db215b40238dcf119a085c361819900f504a61f3803505f6044c07b858f0abe3d84094807b0a8614421f3c15f05f50bf601a819705f61fe40898045178a08647a6815725f23b6201ac7f9006a0bf410c8f0c85fb00d477282fd1e1203d417d836d0ff2044c022837d02be2f1217ec2fb006a3b9401580f50ff2044c02287410e7e03dc2aa82fd1e1a15141be9367104a223c1f7817d08223c442bd83e70a6e18f44d9936d1e361c9c1b544118c8222da1f7c0351dca03d417e8f0d06fa0bec01581130a8a4d9c41086390aaa01143a0873f01ee50cc00785370afa160478a887f1d990bee01a82fb032e382a1f3c7410e7e15ec29b89c90caa3c6a17ec035032e1fe417e865b1e350bee01a82fb1c150c061d18e5285f71fe417d82191c390bee17d82ef01ea044c02287410e7e03dc70c8e211c0a161429b855f1c4a1c3c6f586450a764c9496a88850b4215b46ff805b11710bee07a83a31bdd04760678f3e8223033c7a440f58ff203d410c8f2681eb3ba401a8f03032e3c8c29f811301ea3cb43878301006a3c0c0cb8f2301ea3cb43878ee90a7e044c3a0873d0b0a047417d863d0c6606c471c8ecf0222014217dc0351e06065c791811d01ea3cb43878ee90a7e044c17d85a886033cac2b782fb910a4b5417d40f5806a3c0c0cb8f2305de3ba43a084b50e7e0a4425584a301ee157c2c786730a6e15942c28f2b0c7e3cbc767853f02aa3a447074035806a0c0407a8f23023b057c70740f586021fe42aa8c210aaa0c0408e87f90636044c3a0873f01ee3c9c1f38f2b0ae2173c1f785370afa16047978ecf24fa38e407a854505ce1cf41c1805110424d943d6857927d2199c35f86c71e3e3cb43928dae87df0c0479383e71e56173c08e85450ff2044c022873d001e50cc0be8e39070601444e988250c2e55021f3c30107ce195479a43e78e8215ec39e863086031d0439e887d060215ec32b863086030474180837d06fe1fe410c8e4286030c041cf8e5c86030f9c3fc831b02260c0443e83e7113a1fe417e80350c8a3b640ab8e1c87cf21f432c839f1cd50e6e2b5853f28d10d963fc821886030db46bd42fd8e821cecaef41cd839a1e9210cc7410e76086208ecee9073e393a01ac0350ff21d0439d811d1de608662ad82fc823b00d477487f90226011408e8395178904761cd80350ff2044c02287410e7e1cec07b855504320d9408e8ef70afa14dc4b389590bc6258210ccee90e821cfc4a985370af60c0208ec555006a3ba402287410e7e03dc1b2811d0432190477a857b10ca14da08ec0f7008a00d42aa8ee90ff20c6c08e8395870238d21b2cee91dfe1954180c39d1de9086610c89610bd62fe210cc5bb0b5e259429b411d8dfe1aec3a0873f09561cec39e84b112b20e5429b843d08ee0f9c77f40358ff20b9c08980450e821cfc39d873d01ee047401a82190a8a0c042aa836506fa2f145ef895912aa2f849b38537104215942d8857b0afa16bc5ee8bdb0c82177c7b786bd0f590d9608e80c91c1d0c0610c811d006a021c3fc8113008a128c39d84b10602157c20a83650ad60fbc79683e917ce2f542f1935887df4f9c963895c86cb3c8c7a9837d07d22f52180c2190a8a047401a87f905ce044c02287410e7e1cec39e80f706ca0c04791837d17be25644aa8be126ce2f6c2ef8537104219042b286391ea21eb49c385831daa3d54364934886030d9410c87f9008a0c041be864517b50c062b582190a8a047401a87f905ce044c02287410e7e1cec39e80f7060238e431f838300a23cac5ef895912aa2f8441092d50bbe14dc44287ad0b0640ec35e8f2e86cb086408e8035022618f418082190ff20c6c0898045186e3c8a180c5450ad6169444292d527ce0bee0288e38843304743fc81130e821cfc39d82191e4e156c304863d05f63c8c2b5935907ae0f8c1f48f1f1e5a098635787231e69086608e80870ff20c6c08980450e821cfc07b8219082209842af88690dfe0c041b283e3178e256c41943658e821cfc39d8f3d1e7218242d685bb12a614da180c4b50956128c258856b060245f43b04261823a021c10c84110ff20c6c08980450e6a391c1f4836b178d086608e87f90226011410c826106ca1cd472383e9178e256c61a83ef1e9930d63a0873f0e7603dc2ad8e3f0a6e16bc3044735808a0dfc51343658ff20864130811d008a15ac39a837f22862f5432183e91eda0d947b04735823a086413085910636044c0228e4707d20db45e342618e7e1cec2af86af0dfe1c8c3928f5922fa392210cc11d010e1fe40898045094612c420a855f04321cd41308c35178a) (q (ReplayFast.packedGroup 6 0x121448988fb296624ac45bc4d92c39223e00f800f01221034176888f2246141c49289092ca6244c34188ed041e078405f80e522a10f7e17685071df2007c007809122463bf422484bb1212594c48983df08f6243c26a84f910da204417682ef23fa0e64903488f803e003c04882ef05da2424b2983e90a0e223c48988b7118f16ec1b648b790d244ca448c2c12895223e177912911fe0cec7da440d803e003c176840d255a3bec44888b70122223c74448b7916e0bb477d82ef1e2e11cc47f83351e6522de06a801f002e02d475388a9921e027c46a48a18b2e11f447f489185da3bec179840f1e8a0f84484488f87d22422206c2ed1dfe007c007840d07ae0fa40488e8c90fb0adc701440d8f5a00d413f828d10fa223c01a827f051a0834448840d08e622844c2440d8e7a26444c7852b0a6a1bcc2068988912300d40fb8ec8911f00d4764888f0902224445081f7130922861778f1b05da54c2448c03504fe0a34106488f806a09fc146887d90fa08344c3487d806a3b2400f800f03de07ec04a8e8c90d30eec48c4865854623b22bcc57909f120ce166952c904b4cac27a459587de16544cd47ad8b2a1eb2410c2f105da52ba3fdc4ad0a191fe63fc83a9073a42f23fcd1d9073e430a3e4c4cd09d61dfc28647ad87de23fa3b1c763139217a44b847638bc617944b7476189d210fa39ac4cd0e0313a428646c9ac520d141ad835123f10cde19b83431fed0fbe1f782ef05da1b247fa9001066a403a364c2ef05da1b241a0834d23ed1b2617782ed23fe0cec90b46c39e7623b22e6c4db0576580a072c8f3003e005c05c80b301ca1afc49584d909761b0c47982bd09b2007c00b80b9093a0bbc17682f30b9a10f423084690d76242447f8763099e2344482883d1d762464363c5bb06d11b0e22484f910da4a34123942f24b2236c48c81bd11cd1afea598787048623ea357c3d70a0e244c224800f26a6026c25d84a50946127429185af10da21bc949928d10a64a5c79d88ed0d5e0394057890f09aa0f2421486bb262e1afc495925911ce22cc09988e1023653a4b2d46bf83c21294251849d0a5652443c193eb123205c435ec19d11c11abe48988d501e2136c06f95c3058624aa2e6c4bb093a0bbc00f801705e602e4479843d0b9a1aec49582bd1c0519ce0f084a50946005c007871b0e4208c4a1882108c13132ca6245978c120bbc17882f30b2e173c28585010a0e0cd478b8f1b0971165e17782ed0ce63b8c2cb467385de0bb4a44459785de0bb42cb84528c130bbc17882ed05e6182422985090a06522477184b88c130bb428585010a0e3bfc77d92ac87df0fbc17782ed0c1119561a995488c670d647f846098bd63fc419e8ff28bd70d2419b8ffe87df0d441f745df889213e22e7c50b0a02141c7998f352559173617782f329e1171e22485af89ae13e22d2c4cb0821165e28185092559165617682ef06d515e622b846113ad15c6235845713c5157e230846b13b5150e23585428a8b0ecc1dd89c88a870ecc4e6453f88c226da28dc5070a231cf427592ac88230bc4176838e87df0bbc1768357068a47d21f3c14d03e50e561ac853f00564d9c9bf82fa86cb4c941a5941486531474293860c85fb022451442fb80860d640304291809209860148328843315042d241cd819244d20cec2a10bca13043a540518a8a01420ccc19915ee166457c41998b3a167c5b64197a5ae1334078405b806e1f2201ac05b006a3c7c0678e0e82531b7c21e411d8e263d62022c4ab096210f46ff8e291c16385410d841b1a2900d602d8035008a3cb201ac05b006a158439f873b08060982022c035008a00f413f828d0cf6083c202819c82272edc1218baa81eb1c243898f4280b703d402d80350ac20bb40228741096a0a4425584a301ee165c76b8f0d1c3a065c2c7867306c23d346fb8e9881eb016c01a91f1008a0c6c2cb85951dae3da407a839d1eb903d670e8287051a15ec2c385831e9a58d476c823100f6057cb0a405b80b600d48f880f5032e15ec705839d1c4103d601a85951ed2165c02d80f5033204740898370823b11f41b841138e761cf424087fa81eb00d42ca8f69008a165c02d803d0ac20bb43a084b5052212ac25180f70b1e19cc1b08dff1c2a37ac70c931907021c4c0aa8bdc80b700d40228f05039e016c01a91f10b2e03d4320811d06e21614089411d8af6047207ac05b006a01142cb812923e2158417684ab09461cec39e80f7039a065c2bd85b101ea04ac28641cd8e8212d414884ab09460dc42c7867311423d52094c05b008a00d401e856105da1d0425a82910956128c39d873d01ee16440e68371025219cc286859505c63da498c87a2839b165c01a4129895600d417680f70ac2128c3a084b50522164402d83710ce619142ee8045007a1cec39e83931ed24c643d0953d0399016e01a91f1008a1cec39e805b06ce0d840948587033216547b4963508fa1e8410c81cd11223d6210cc6451eb107365ed83811c9106762ca8f68833300d402281cf1e0904a601a805b06c20d9c2ee80451e0a1cec39e85951ed258d423e80f5039a198a089c6450c823d4207ac73d0e761e847b9839d1e35016e2ee8035096a128c28d40358226011407b80f505f600d40cb812903321634969805b0b1e085c2af88b925f24bb41b984190866067410c8ef50746) (ReplayFast.packedGroup 6 0x75c29585230e4e17fe0e885c28b5740640a791dc8b4b03bc48981d70a89165e3dc874a8a3705fc4b74505867e18ca180c99702060bbc78883011e05070608182ef1e1e39447858f288207141408181c11226194c30441038bfe23ec08181c1122603b43d686150b2e23fc23b892b056e146c46887e1056e235427388a901bd146ea4e876509be24f2081c5a50a0a070448987890a46005c00782ed0ca6195c0ea81cf117223cc08d851b0ce6040c1c0837d20e641ac0a890608207003c28281cf0a46075408d80171172195c17782ed12de040c8c4836d1365040e0e085050c7a0bbc176810302fe20c40a8906b0b5641b2418c1c10a0a18f417782ed20e641dc2d5c3350b55146e0e089130f5a01dc28d467392b2259c2f4894c8b4b070448985cf0f590dbe22483ef06de14fa0e0c8310ce6070430a895d0bfe58c42d245ff83ae14122d2c1c112ba20c433984d90c2a4a7427d82c30bfe1694ab18936906314140e08831125e150c339861501d625844ae963c90630704418892f87660edc4d948318ce6070428286150a8620c4161895d289520c61d989388a8711241b785428ebf413c1bf90f88d7b4e5c10546738a0a196428288c70382274c1d98505118e07044e982ed0ca619ca2ffc2b7057a264a2d2c7390c2a21b4437928d25be1d943af826f056e267c4d1837510620eaa0e0c50510421414463892b0b4a185449284c1253a0adc16088fb0382239a2d2c2ed0b4a0e422efcb6929391696282864f0bfe177441088c705de0bb4495892511c2136426082a1076e1d2c47f88c506d220f42ef45058b4a244c43485048b4b14142d28919076a2412282c50518422f6caab87ad0d7a273c479c4cd11e609f496b46bd925e30845ef8bdb0f5a112430a891311c213f443c87bf10de4a5c35e897305e20bb4964894492e723ec46a897313e30ad4ac049ab93561c3c382927093574a04384926e92d71d8c924492f97b6555c3d684490c2a03b448984fd10de4a5c4ad896b09a6249435ec6bd123114166108bdf17b6555c3d684490c2a1db44978505122607b43d584d312d723844a2c91913e21d9a497c73d0892256c9568077298a1d8c3bf891309fa21e43df892f135625ac2f3899e925f241461a89450bce24ba61ac2b52b022382610cbdb05e614c429184110c190bce298852305e618324f8c9190bce24124e7c73d09d6141c29885230c160bc417692ad00ee0e343b1c76313e225cc2f389ce97bf14c429581bf0c692f6e298852b037218d2479c4cd0a2123b63c08de88ecf59f427e46c38552521a35fc767232519ce34192488b5f0eecb3c42f389a6182a0f6c1ed01d60bcc47d4447819243f2179c44705e62f6c1f781ed12b612ec169801f002e003c17687072b8202e43bd88ff250a21bc94b86bf099e02441b98925121219cc361444783da0b4c278801f002e111c3bd95c101d1111e0f682f317b6256c5ef81ed12b612ec22485af10f21efc4379297124a24241f48f3b11e623b422383f897bf12ec22485af10de4a5c5ef4447a52e111c5efc4cf0d7f2494482829b2621111e00b801f01722494357890885e707b416984f105de0bcc36d8447015e1afc4794bdb918e24625ebc29b26852f5622b93428a6b1304b4241eda7f206fc39e82c70f0e231c00f8017296602d45ea852b25ea14c431a87730eee12745eb853503da12b4298801b05be072c981829297af231c291801f001e0bb417981d10396104408d854517ae084404894130e3e12048c088db12a52f5e17782ed0e321c5c1f7836b2302254a4ebc4c113ad2f563c385310a561b7435c8235036218d25e3d4fb102d2eae25e890891b70bbc17688db236a0ce44f1c3471fe526de393871f1bf125963bd8de891b70bbc17691f50caa4862463c9b70d8e25944db88db09e60bbc17688c70909273616b80f092cb26dc4b286c785de0bb41f786c711fd25964b289b70f06135c46d848111fe0edc4e6890f13c625c4a9388d493c7005c00f80b905de23fc48788f3063a02848ad48db8f06236a4b8c45712e2593a4edc457013e52da4ebc29b1b392736260895d104224924e4c3b309f5256e06a895a936f25944cdc25d123d264616994b2931353643834987a45e21ba4c2c14f029125c697884f692cb075c47d49618766267a4aec4bf1209256e39e955a92ab0aac2fe87549043134c41048dba9660b4c177801f002e0bcc3c191a909da1b6c0598446911f05ac039940e90cf1aeca2d4387876a0e1a432c4e501a60f246fa964e8f6b046c108467d854651ea2e3c4d329dd103634f82a9041d0fe60f082cd2acd0e66224840d0976129425182f10732132426884cf07f2244c49289050c2219f42e3886f252e4c440e789188d07481c1c190828cfb0a5414d829f11f623b4a3d88f32d0a03ac46a4611920a2494298852305da1844470948d0bd2231490a908f107a0dfc27e43e9853650f21efc3b310cd0e66206839909a6133400f800f012212ec1768909122624141ef83e90766481a1efc90508920bb47458e8722460f6c1ef905b06fe13f443684d710210f7e1ba89048733007c00780910892103425d82ef111e2494484965310ca1cdc33f86830cfa11ec199848307be243c3da891307b613548948e8709f221b440883992265219614a8277089212ec49289092ca623fc341859710ca)))) (q (q (ReplayFast.packedGroup 6 0x220c7548e8d26ca01f441a94de837b04447bc81bd0e563d6401a8ec91c5a0564770816910fe16543f98353259a3bfc97394631d1906f60888f59045a047471680351d9217342c68f1b0a3203e410e858f25a646947a48557036206f41ad8f6b1ee618fc6c84519823a00d47648e2d02b23b840b485188b1b15040ac8029068e4eac68d823f2855087607c85cd02223d64116811d1c5a16342c796610aba3aa477f821d06a6346a2e6c1111eb208b408e80351d9238b40ac827f051a3ddc10681f719ba33045d0834706b608740b48f1b1e92173475441119c5a044411686111ef21c7c3574611801e08b43cb80351d9238b40ac80290e820a3425886110e4a3ddca2487e50c7221fc77080f90b023f340a34611801e1d8c116811d006a1d0439f827f051a1af41068cdd1982263410d821d1dc23aa42c096610a6e3c6c2a99530823b1bfc08e86af1ef21c143858f770d7a3d2208ec6ff006a1cfc13f873b0e7a0a347ac811d0e1e4e3c7a48f770dea561c28e8682845b20841168f1b0b1a38b406180cf1d5259847a4422d801e208407c87410e7e08b47ac85810a6e05943d6422d9c5a08b43b944078c22042a116c0351d921504716834710420564014822d271e4eac06780c9110a3d2474692cd2892042c7bb81ef080e024a410c217006a3b24716815900520a1c39e828d1dc208c411791ab1e364d243f992cd2892033c7bb8f490c2210dc08593b30a823d623d6c0351d9238b40ac827f051a15442a996211eee54c43d2c1f717311e5e3cb80591cd63c6c1cf8f348f2f38b43b9c0c31d51066e39f82870e7a0a34118822f0afa066a35ec0350e7e09fc39d828d0d791d8e01a8ec90e7e1cec0f781f71eee1c94add46bd8aa21af4add46c78e0a086c66046af8e7e1cf4a9c4683a74a101c1054611806a3b2439d81ef03ee07d47bb8e8d0e3220aa2e6c58d2cc11656143828d0d7608c49b04571858e56622afc28904f6082a2a2c5c90afa0c0c2e245438c1e15641c745118e761cf439387a287ff0ffc208c257049e2f021ffcb9704ba2e821ccc2fd143d0bc66ae82f086ff002c9da436f876e0eec6bd430186020dbc83e837d20e10dbe1c0838323fd0c0691c908506fe482a178cd5f08a2358a0f6d259251e4bda0e0c1e10fdd040e35d8dfc81cb1e3ca804017856e13640e0400f81ca0c040768913020607b43d684490902005c0dc800f11f624ac47f88e1056e0edc27e887905df1efcac0401783da03943d6848108920c0407689130206005c47f88d1076e359a0f6c1ed060203b448980e50206135c06a82ef0e764ab4277857106de21b4178928d002d0dbe27e84f912ba208443442f186020bbc07280ed0206003c0e187a9103e1732177c00f060203b448981ed01ca040c26b96590f4a247c23584f910da4a3400b81b9082218420f6c30101da244c072810309ae12ec26884cf03da0bbc48f846b09f21844436928d0372005a177c30101ca03b40818913001e24ac26784bb05de1654363854485df07b407283010946127406a82ef05e20ffc2408475073223fc91a831d121d07b607284d1060203b4081800f0f4a1e9c363830101da003c07284d102061e9c48984bb09ae11241b741039226003c08188c7234e256c0f684d10f550c06072800f01e222843d641c189822f5a072c3011226039428888c70382135c4ee836f89f221b4946854281cb144441080e50602244c00780f109de0dbc1d9890486df244c0e0810305de0dbc2af878f090e19ce90b83a92475157e08182ef243e0fbe1d4924a86df436c872878f090d07061b7855e81cb070425d851101ca20841f7886d251a0c0448988c70a87070c00b43ef8602244c26b854307de13e2072c301001e03c425d891309ae1444463890908c213e4436928d002e0b3c07488fb0602244c2888909124a266c36386af01c9173e16085798c42512a180c7ad0a0e14040e0c1c1255a040c1804511820615e42e787ad0a16141c2808511050a1dda2ffd1a701e1173e489857903da003c078899b1226003c0f6810327d626242ca45798af21eb4076850b0f5a040c177892b1232235430b85cf25220e7c9194579801e23ec00780f11232244c5d580d50bfe1cec49584d9056e151426992ad09de15e4436928d288d17fe2ff800f11f517fe48989dd121224ac23082b70bfe512a319c4612685182627587708a8b1514b1885ff8c2e24622a1c95d09f613e42a185448b9b003c2e689ad049e263a2e6c00f04ba095c4c145a5859a1dda007c1cb001d088e278851a83bb0774111453f858a516a298c4d91ec914ae1608da68a4702742e6451b8f024b721f7c44907de14fa19cc2c31c190bce260965a85db54740a7815d23d9007e0af815b1fb5006e1638772802f24ac92c88e6801f003c0eb82f105da0e3c1798390801f03bc48985a5125e16942958523001e07440eb85c4801f14c4291800f03ae1832007c51b0b4a48fc177921b05da480c19c8523003e005c007801b037e0744414811b23ae254a28dc51b0b4a040c2ee86090c66236c2ff46338f2e198a304c1d70ec5146e2ee85a50a56148c0eb87630b8a17040b387930a3605222ffc96d1366179c4de45a585de0bb41b682ef05da16941b5451b85da4924341851b2105169630485310a46075c30685a512d614c4291860d0a565a1c39285fe8c13) (ReplayFast.packedGroup 6 0x1bea08ec11100021cec39e81c301eb142c4464095898a214202dc5690ace3dba000c001008a00d40ad815f1bf500dea108233028100060cd92f9001e016c01b81c5033603e40228591006a1d0425a873f0956128c25880f500023ac42b58095023a162c29b85392756220c9b2831f009e392a08ec4b1096a00d425584a31d62025421e8d870e5e518c0668e6e812b00d420c841b083a3b142228e8e8003003c022819b01ea00dc0e280f9006a1d0439f827f09561cf414684b10a8202542ae94630a6e082c2b2858b0b4e10f444292cd00022e646708cd7021604e40198cbb0d9a3a12000c00f008a15040cd80f5038a1cfc3a080f9006e02542ae85370aca169c443885d11064d9444292cd0e7600d4146827f28c6082c35b83d7096212ac2c5843d0cf6016c39e82f9023a4fa420d80011792362c6c4846f01e604d4260965b191214f445d411d83ea39ca04ac00f008a15040cd80f500b600dc0e280f90242164401a87410e7e09fc255873d051a12c4106811d0ab214dc2b2858b0b4e10f439788831b0e2f3c6cb8cdd26ca137c09c80950d9e346c20d82bd03b9047601a828d04fe08340228541033603d402d81c50b2204747868f610ad64eac0fb88851106337496693650e5e042c36780011d3e0c7c20c8444823b01142a0819b01ea071408e809527562214966810903ee391a08ec035051a09fc10680450a82066c07a81c50b222e6466e872f0d7604740838c13259a0724442889d275615bc788411d8e7a0714670873b19be04442f28cdb0f361e7466c8cc509b20adcac1948480b700dc0e2819b008a00d475c854102b6074c78380f52756221496692e71cf2518c7a094490052385201bc1c5033601140f98eed25f200d475c803702b6150439f873b1e0e03d48c793ab03de047444292d500b60f5c35b85571e7a4f9c78f41f3838a066c022811103a608bc0f980cf1c0903d639f84ab0e7a12c437f889901e907ce2a0873f09561cf4258871302b607cc28786851e260e3401b85410e7e1cec96a92cd00b6042c1eb81ef0d6e155c78693e71e05143e2a0873f09561cec2588e0b1c4a463c9d581ef110a4b54966805b1e963c941eb86b70c26155c38a8e1d087a38a42f4841b1b110e3644294db1e2a1c5444c422f806a12d425584a309623abc7588dfb02be1a120e9d2f903350716022819b038a4be42c895cf1e0d07161ad834325f2382a0cdc045038a04aa0aac7bf287904ae0228591006a05a4512803502b60554756411d83ee3d0204ac1f71e25011604a81110cc200d413f84a30e760a34258812b1bf6066c70a80450b9215143908e29041a38940fb81d30b02397c2e28e1d0aa6103c70283e1023a33b20e9ce29006a37ec143828d1bfe08c40a68b94808b066c70a8661006a1cfc13f82870e760a340b281d31c4a1634a30820b0afa15fca31823127ba01120e9c00f1bfe385401a8dfb0e821cfc13f8287051a19ec38881f7041a074c714871b0afa08bc66e898d0a6e154ca4441d3801e1aec10d82311302143c660419b806a37ec13f828d0e4e4e4435e8165041a38946ff819b03ee074c3638e2882570254088866102560b8c288412b806a163c04a8111071a05940a585950256168c1178e950b4608bc69d828d050e08c401a827f041a033c76881f7043632ea117c287051a46ac11781d28b47033c0148f411e0e512402493808257025408886610e761cf4390812a8b2b202c04a81110cc21cec39e812b0cc215fca30838d02ca1d0439f871b0b7200544568419019e3d047a188751da10e3633093910b92151439085950b460e344058357069a0bfc776438d806a0a3413f820d096a128c25886110b9a0bfc70d840f071a056439d8bcd17a222f45e285e31ec1184601a828d04fe08347a081590f49173625884ab087a00d4146827f041a05645cc8bc903ee3dd420d8f128b4700d42c74595806a05243308545272216542a982ff0b8a202c0ac828d050e160411884b1095610f439e8bd317922ea43668e948b2b056433085c90e424e4478f8f2d2c463ba22c7c0cf1d71163639095ba83f300d42c68ec303f239ba2c6c1f726ed150e2a7865b0c15143e2d993f285f300d476281f51d09074e38d86ae812b00d475e81111c32056401480951daa011c0e982f90a863d5436587f3259a51247a98f2306ae0d3479c8eef0e46143a2a1d1ab2af1074e04a8ed5006a05a475e8e1902b20a1c14685951eaa074c8d58e9b045e514a0e9c111012a3b5401a8ebd1c3205640b485951eaa1d0439e86b10cb24afa04ace192af2386404a88af086a074a04ace190a8600d413f828d0b1a168ca31820d0076025406784051e71163603e85a28a87386478480491dde1afc71f80351d7a05647918f4f26fe51aa13ac04704e914f694692588a3300d46fd8741096a128c39d8deb005e04240798e1d02fa197c2a1860a8a1f1cfc39d855d0a1d101e01a85410a7a3b0a0e2c1c506b20d6c78f42f98a2e1fda116c037104d087610e8ca30c2e329a10ec6210c3637520dec85718d10476333854b0e06376467588a70b6a1edc67485e505f10446716822d023a04447ac81bd043a3c6c8d58772843b00d4764854102b200a41a393ab019e22147a492cd080d06f601a8ec902223d642a0822d023a1e5c71681591ef215a40de92f91e360d1c9d580c30192)) (q (ReplayFast.packedGroup 6 0xb6c16f92b091df018c3d6401d803a23da3cbc8ef01f603dc3cb48ef8a66149430681c711ad23a607c80f71d55239e07c80f705d9238e07b80f916f9238607c80f72379237607c80f70cc2460246dc4c7081d235607c80f723e646fc0a7903685db0bb4a8e918702ae46e2463c73d059a4ac245ec2a727b122e62f2927484d709ac0a68eda82c71cec1718162915f4b4cb22475b89a61d6a454d44d294e1dc2453c79b0e0122863c893cc863f045418f42258452089414947af8f5e01aa44ec6a50e592266254934e911b134434e878f2cda17dc2f687570e5209e42d6933300a1222626383750935221e3968b770e6515462a8854f0ea502e60058009017115562bd855502ce501a442c2d72809062601a81888bdf1e542f7436f87660dba43fc0d52a451fee25287fa8cab0d2c32a471585561c52141c77d050514a607e852890eb193caf745eb89a217aa434c2c5262d1a9e26986a6821b07ec08645118f0a144242ec5f5270909ae01a8ec083b709ac0ed48578566460a428c28b2c2520d60c69626801b0034ad748318542539a10cc783043120be1dd84fc905713b499481790ad520a62768827854a0b1c2c6482183d219e22c6c7810b1a146a405c2c70f0e52ca3fbce6104690ebe159848f09260ebc817884504ca4dea3f9d46d10d9159e3bf85668f9703ec07e873d058e0a4a3dbc73b2bc11eb6017935b26bd153614c88dc80571534015471581f603dc38a47978556064a0b1c2db02c64ac23b9c2b7056625f2308cc3f0c211c563038192836709dc07d80f7032606e40e385330a5a06cc16e80f901ee1c543b9879712ee25444d4893500e6186c7cb87a5a186053c8594797803a1dfc387477381f203dc3b98797126224b44a0893f0c360eec8ec898520291e76260840e8f2f238c157827701fa03dc97b80732526205416c931304ca0a5cab0898b13da1d3c106477392ee26a449a89a700e6186c1dd90e08ec73f7c0a890028eb31864a7c471d8e3a549422b89ea8e3b279c29889e08e2b0b74169870f8bba23dc48a8927003a4b0430383b512011b3e12e86ce8e071e14a5946fb85665a0a37ac4c90a191bce38c82108d9f090c4ca401d803a097448d46bd89d61af200ec01d0d93093c47446c7903620f4942401d924203e407e8243003a23bc13b823110661aec3718927155e242a35fc79b1c451af63c48e2288ab4b3c22a46b789b64d2a358c4c12a2d19be06a866e8d5f134cb3b445f88be11ba30fc4710c3d1a5626d846b0d23130427c468789b21d9210fc73902d6186410f468589ae4d0a341c46108dd19be39e82d32561196e3b2864109f50bde1df82f7240118a63c289908c4b0ad415b89488c3f132438046138c26187c892834d2235187e19d83412239184e7d28fa3066a3e9a308c8e901de093c47b45ef899a388c2fd94788bd71a7494d409189da575200ec00d003a03f407b820d04161a9404845db8f524b5a250c71b0b850a0e2f682830eee127425492d704f6176a141c27705064b5c25085da881307d420445d18dd615a22e6c3b5279d16e609993168b4f169c7dd80c921f5169e05f80c31f4d168eab78d40866f1b24b1585eb066e3fc22d0c737098a1f520bcc17928bd165e2d981688b2b1b6431796728b1f115c27c458d81321dd22b7c4d508dd15ae37586e500a1103e14d946f05b1023e209808f081d15a627687708acf13ac266877501321dda2abd2bb25ed145604f954c832300a40a780470a2a23320c4c18903220a4a29bc4c924c61434253808f082514a62be867500a1146627586368a2f1d5c24e84a50eea4ac40f9402b80560d3402387ca827b149c0f085290a3a04f204cc58325ae174404c45118dba389a287c66f07f61ada258c29b2c1d11be25e84f8888b499410d91e680a7014c21188b0883b1be49ec86f2880f15743ad400f801e57421c6c00f19a90d960079616863f003ca1642f9801e1a42146c00f2b150a1e007942684ff003c9d1422f801e500a10cc00f105d07e6007950c83eb003c9ca41f3801e187a0eec00f0d0d04f6007813c83a7003c31241c9801e18a20e2c00f298d066e00794c282ff003ca5d4141801e17ba09ac00f298104ae0079392823b003c34a4109801e1d6204cc00f0131014600785368043003c010404583aa070c0e7863d008a495c32e924f00a2057c80f4051a03e493c91d90e9210e0d64a3987c5046e4b544449325073e48349128f051cc246bc8f0856d0431011691d81d5039e43a4022901f00a246bc01490870702018c084411189da1b6c3b840519e0a4834843834d00a24dfca39410982fe4d6c084404583aa070c022924f0cc2497a022d23b203e055c8f08e610089004e00990e9008b0e7c9124013873a0e8c868400180260114000811105c612ac143850b0a2e4e3407480f08027004c095405b898213642cb4013806a0a3413f801304160504088800108921cec39e805b03f2337c670850b05c6336400b8cc480270444000803504fe0a34009820d00b71c8c09a401382220114000811d0282004c39d819b080e1cf407a81350c7a197c32c86ff0e3a016c2d08885259a0714203815b0a3200a4a24935f1c8e05fc7b041c5806a3abc0a483651c65066e391882a80270a1c146803b080a4f4428e9315002601f497a82330e3a04d20a0c04525f2145a09ac50b05c6) (q (ReplayFast.packedGroup 6 0x8b211ac0cf1f4108b645893e883ef00e439087270ee616c42be85810a3a159437f82350cde090412387971f8e3f8c7f581f70836199c2a5822d0da23f74455803b113e0f84345479782b2033c8bf466f8af6160439382350f2e47840678fe8846b00e439087270ee615ec2b286ff00aa05340a9823504361f2c3cb901f0cde40ca3e5c0550f3e19bc7eb47978b661e5a11ac77302a605342d9857d0af614747ec9035046a51023cfc14d02a63f3a386c15922fd0f861eb83e127a23f72120d1e5019e3fb201cc57f0b021dcc3cf870d02b245ec2d98241007250cc2bd823523991e7e38681530ee51e5e01c823528651c362bf85810ee609042d9857b200e3f7c0a68fcb1de240143208ffe84831c8439387730b6216cc2be85810afe1bfc1208fdf239e474488981590bc245ec8e191a3277a3b5ca3342418e421dcc2be857b0afe1bfc120814d02a640248058fa51f9617847f885b3046a3c12120c153200d08d617185b10b5a06e411a877b037908d62d882350d9e090232dc81b107a205494682b709b2130432d879c8d9f4a8c9454241846a16c42d6857b0b2209046a786170d9e2ceca3f88cf112e06e432385e518491b3e3ae80ed1a921e9c99842418b6216449628c770c32511c0f688cf1676225c32583bb01da352211ac5b10afa15ec3cf82351aa2353c3cb93eb09822cec26d8cf709f63094436929303724bdc63b42358f3e16c42be857b04824fac11a84d70d9e0a6c26089d719ee4d1458182b303722c3a367c57d0af64fac2d88591169e1b3c64792832b3e4bda367c5b10afa15ec3b985812ce61b3c3068833049a337a120c79f0b62366414d82411b1e130426b8cf7268a30f415981b9192109062d8870d0b6236642d9857d0b0215ec120479f8b6216cc2be85810af60eec3cb82351b32363c0768b51048312c415a84e505de205464892930482037c959860c846b16c42be85810af64fac3878d8d169212c415a84e505de205464592932ce6037c367809b04691e5e6a8870f1a911dce2d885b314491c763c3801a8e2b3b4c2984235846a1832387c7850c110906387824117a51c3e94581b918751b3e2d885b30b5a15f42bd85910d9e1e443bd8ab12b72185c46788970c9609041dd8bca8d9f1b3c1208bd08d9f1b3c158829b05b2206c41e870f27d61e145a484c125091c3e14d928b05ae1e9c386c0ed16a11b3e158824117a20a6c16c928b102a2f4c94983dd265a2f22364c5e311b518362d8860d1a0a16cc312466f88364fc49f4462584b22ea2306c1cb0b5a16c468c857d0af6149c28e8591183a183468e860b0bca18943cf87871a2e347c0ce88c3112e185c32346258036347c30b92748c1b16c460e85ad1a3216cc5d485810a4e14743c9862509a618346888df10bce1c348de46258f260a943ab87250b6216cc2be85810e5a2ea41298cbb0d4a344c3129273173d18965d482591a0a03bc68b846123ce05348d9461d94da0224552410baa32042a308c57d0e36170200ec01d1119163600e858c8b570074413456b803a20a22b3c01d1055102600e84088a9b00742b54099803a0262299c01d0acd04f600e813c801f0074007438d803a0e321b2c01d06c914b600e963285f3007417c4525803a1872146c01d05190a1e00e828684ff007413f4219803a08620fcc01d03f107d600e81f483e700740f941d3803a074a0e4c01d0391071600e81c4833700740cd417f803a05fa0a0c01d028104d600e813485c30074435411d803a0472084c01d0211014600e80508043007401042dd8c42223a16dc54111dd09ae36d93ea81ef11ac9a1401d803a075407b88d682c73fa40ae91ea81f33f4c07c91e9029e409a07cc15d02a23f9a07bc8e311ba0076299852d0a4a03e407b801d037e072c31a826b05ba0b6c0b188d50c16238432085ab02910b6e16e826b0a6614b400e81bf0c6a07444a7861b1ee23dcc16d42dd85c60072135c01d03a2257c16e88e904d50b7600e81d111c6257a135c01d03a2257c0df897b0a6614b431a80f905c20b743e592b113e618841354163803a0a940b1401d803a2452177d47d2625007600e88f681f71794177401d81f600721d7c3bb0c3601cc1d795f881f7153407d80f10a6614b429286110efe189431a81bb0b86239c46b46258c223adc98f88c70d9d153607d801d0cde0aa436442ef8776130494c40fd85324a2a07dc8f701fa4a2c07d80f7052a1534387819281fb0bbc4d7862501fa1c5414c89748e2b57644d786250f2e25f430d877305de1c5416c881510364a3441e80fd0e3a22e430889eb0776492a38ed5d9135e18943cb897d0e2a03b44f587a709ae0eec27e86831d7611a438e89df13a226fc0d9c69d2b2503f606a80fb01fa071c4b488e7036603b43db87a68c4b18944a4889b12fa4bdcaf6929304ca50a2177c9af05de25f444dc1bb04b225a2177c2ef12d209644d742ef935e0acc2c88715038e16fc4ba89bf07724a0c177889a8e2b1c5447b825d13ed22e64fd85330a4a22e44ba47158c2e1c523cbc0f901f64cda38ac71511ee153494588f68e2b23dcaec852d0a4a071c2e188f30e761c5415588fb03661e5c47492b091f71c540e380f901ee47cc8df926b02a2255c1da924a91e714b429285c301f203dc3d191f3237e49ac0a8825d12c522e630588b885bf0a14256877685b7) (ReplayFast.packedGroup 6 0x24a446984d508de21b44299589084d178604b82eb05d2034c270809f0bc2216c3dd87e301be09c443084bd12210eb615f83ac812f025c07788f88cdf0ddc028460d85ca0ba426388132919138e47c84c381d6234a212c2eb05ce10921f0c9290cde243204bc25d012e2472157c6ab233d025e07683e1055e192c04b42af855e132c48143e1889211e41f088d2812f24a4157890309c6025c265885511fa0f8424b84c3122d138e15784e3012e132426589b108c6270a271c4e3012e125c48b84c311f9138e04b890d08b223f20e9c68f03a5130e1dc835c86bf1e446f4435d89c60b9c1748826855f0d741578916862b0854195851d00120c52157c0ed055e13ac3c494a9113e0d7c40780970f92143430f849f0c1a248c26184630d62247408886db0c4e110421e80592601130e4bc84c31275183604b88fc86bf025c1af80ed0c1a1b444da84511371183640782af0f92234c306889a8da3118c22c89d489870ec41d6435f855e13ac3c4880f0de90abe407835d06f6025c261835f055e27d43ca80ed109a187c4a589f90da227a2157c2af106d213626487950a1a129c34e966d24c62d1c20942af901e0d7c3ca80ed055e234a41bc35d122d0d7e076835d012e0b9417582e705d221344dd89f5128627bc39c82b709c6034c26383b11052204441b80c701860d7a426c0ed012e21344e0894b056a0ec41d681c312fd213642688152ad6248a426c739109a0bac174888d11a521362638922898703b42618907012e118c47e44c386ba245c4838929114e130c17582e50e720ba446980d309ce204442683eb0cf61f543ed879b056e203c414809d10d623c4371872c914f24743588929101e234c4918795055d227e15982b51265226e4f2849b128d223606984e71021216618983110012590a407c855101e11e43e5480f88920f8624d890c86bb0d7442a82b507c1126e27085e1266a593a1aec92910aa025c47e83bf01b60dec24d82b506ba1b24491435d89d6025c47e844905ca0b9c266877f101e0d742cc891d29de5244475823b11e1203e15a88372526383448691a90ee7090c47843e185ce0ba41da84e307c2511a1d6c0730759126e3b989031246126c3e48928893718f424d427d850a09f4299477391a61dcc39b829b056a034c17582e909ca203c40d82d890570a6c1da882a90ab03b4469482b8c36220204bc0ed012d1e6624185ee812f025c469466f856e0bac17384df0d825614a22442b83c25482212c42510aa109a084c67b0e961774a0b4097812e04243e4842a875b0b9c17484e5075a0382215c929012e10ac3cc88f90856025c3c887ca8857042404b84cd0a1a13a427382c30856243470684510cdd10ae08480ef012e133428684e910560b0c42c87dd0fc21eec468888d09ce0bac17389c5133a270c04f86d12b7210ac4e589c70d760072446c109012e0b0c41584cd0a1a13a442c87e111a2226408480ef012e2684adc85ef13b1216642c8e0d11322752435ce0d1219216670689c49057042404b882b055f133428684e901de0abc36188f91087093c475482b812e1e5424d482787c256e224dc4e705ce0ba448b83b528fe0f8630b8842855f243439c83e11239025e157849b012e0424491860d0992143427589288c1b243448384e101a60bac17484510b42209a24dc2af0936027c486449b89ce0b0c04b810912461cdc41484bb098e1434254849b269e240a24dc9230e6e139c1618829098a241a157c097021213a428684bb093e187c49182af09ca034c483891d08ca1832157c4e912461cdc08480d305d60ba415784e509361f8c9a588f10dc6110404d95ab12510abe27489230e6e025c08494b30db60abc220809b09ca20a606982eb05d2126c3f180de8da31384b27845b0cdf1f743dd85e0812f248c27280ef012d0f86173845b07c220a204bc6d111f224a433784c7098a240c04b89068cdf034c337409784ba247412c809711b120a606982eb05d2138422d87d5104f21542f046d18f0a1d7436887cb84ba24723cbc5e3081d1e364819591120d1dce26389028da323e43c689288d630b94175867f098a4dd46f6466f8e6e0bac174849b0ccf1efcab5464b89d61e1428640a38d8a0aec051849887c30f8442c9668821311dc224890d09c2178442d87e32c9e192c3338929021223e2333c4e10bc2216c3f183388c9711dc23e864b121a138448380d305d60ba42d089228c9711dc272885508921784486460d85ca0bac17487370cfe46ec43045e185d60b9c04f842687e70a8c9c5413382660b240d481b487e30fc424883f284430aa434f9504832308840c845b38cf64a5c358458da05a054c8f6449788f2229a212c2e905d61f521f0c491091e1b0421242418be2014204ac4611e7602544628497107a1a0a11ac64b11265272116c23f0486333210dc621253907de16382a509a6163202ac03d0d4a4ef201cc77303ee00e43938721045a16cc2be85810dfe01548f291150bc2471410d803d1e0a062ca3d82470c19086e8bf81591fc50156393879f02a61c9c390822d0b6615f437f90231f52178410d8ff500aa1832116c58123c6054c81040398ee61c840fb8039019a08b202ac03d00aa3c12116c581222e054c7d84055831651ea01cc1f700721dcc2be85810aca1bfc06680552232054c7d94055846a015420d86670436)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8ac16a491d95ba20a4572457589a60d92029c57500a5246e13f85668bd711d41e584d105561a742f5933f233e3d8a2b4c4c11541024623a83cb09da1b6c04887830ad24a9c21e4919897a2a5a480c4752bd211d436f8900922f1e3c6f449158f062642489c77b1321244626d95f68c7f404480a863f202508b6489822d1222343a489c22d122502c605880a90041244e12e824f1981244612b8cb891af2f041258ba68de3127ca1a422d849608b2374c6050bea0142095c12b0041005637886e90029163646b858c921f1a7c8cf490d83fe1eda0fec03503f9242eb3f8d4a921346d432a89e323e9241e2d885b700a1241623484611b05025604480949207532442e490187960be421288ff861656d2095c12b00cd0f461e8867891fb030c80c48fb88d611846e448f9897a12fc5a94571a89a529c2b848f78fde21b2479c4611b7523c62308db491d71a846d98dcc91d3090c1278cbc91cf0aac0a148e583e659ca471c77b234e37e4ae688e18da609fa46fc4bf1569180e30185f300a1237634f92ea91b7186c2e648878a424d4211ec72d110e08f43994097883a0a240b84007800e025a46cc4c109f64b3ca4648d782be3fba46ac18503160a4a469c7210421231e2de872a918709741278cf290c70adc1588d30812f025c4314007812e001a460d28724b122e60b9828c91632dac97b8ca49157120cab248a78996227e241864a81f70a8407d489ba59e59e220ed3fd0839223614f918c821304243a448718982261c34a486b8b361932430d5a10041216e29f964d10d12156272861b00e64bdc97f85cc90870adc9448f64907f0adc14c928924b11ee63dc86808cb7196c989445fa4224b3c22f483b85664d1241bc3b30c4258c2414c3bb0c2e58c2413c3bb19ed204e15f83bb00e63392407c2b5252a4bda3e5c1e11b491ef632d956a8f1b0c24a5e4773899e0c349d34771815e1c1a3b2c6a52b250476268811d0ea519f6352867c8deb0cc438346d585f21cac2da81ab00a11b4636e9491094e1ac405d86b90c4e188c0cd95cb00a11ac60f494ea8c1b1ceca778df105521a7c24f849d0bee17b428b81f3050219e43b886270335138e00e85f70bda109636f86d500a10fb60bb828c86bb0ca43f842eb854a1e043ab42e9ab5a0a32173c2cd0dce1de2172c3d128b90a0e311828284d3186c15f88c0838b13bc0e2409787da025c224846108d6115c483891d121a0f2c30682691252202c36d809111f20ba449182e711a64fac6fc87830c2a245c1dd82e485d3134434e94ef011d09a6306809708ae2434235891d08c2241c23488fd05d60ba439c84d9084a0ecc13489231ada23e41ae89c9122e21b43c78f31102109a626c860d04d2138c2f188df039e245a212c739120e0f2c04b844905d60ba43c6867b0d3a1a9449188eb053e1d2445d881101a6234c12784248c1b025c230890708ae24341e5846b123a11a447e8449097e1304491869d0f1902663b480988ba30c142d5d279071d0b9e260873709b60ad4063882885cb4a1441f82e684d30b9417582e9070a20ec46182690e95138e2f4860c89870eecb37947e87c3189c2e843df89da0b4c0e2c1c501d10eb626b83de85cf0b9c17484d707550d863138110812f025c48883610982248c25e8907097e240c1d683e111a6130c21243e1812e24441b084c1124612f448384bf12060eb416183e111f2130e1ae89170bf659ecad4891d04a223aa1f0c09712220d842608923097e240c1d69675122e025c48884d905ce0ba430b8765119e1ef41dd83aa86c3025c48883ad09b21ce417582e906c20f84212c0eb11f10d8604b8911075a136421288d306c21ac448643e187c2234a1d6c361121a025c48882eb05ce0ba449484ed0da2234c06984db075a23e416384c309c6248c3c08775284a3c642198f4689c724a41b0890d09da0eb447c84c3012e244436888d309b6138a261c097122212ec26085ab12450eb604b891112521b444698361121a13b437a89170986248c3be94a911ca025c48884c312460d844868073075a36dc1d983b7097a240c47e817f120d130e26d84c28deb1b44469809712220eec1d684fd11ca21e43df89f10372237a368c361121a03ac47c86b1aac61dca2f0cdf9086e10ec91344258e721092271c7370849130e06982e905d61cdc26087d510de1a42212c2eb05d20f86069942486c3109404f84e3084a027c46980a111e20d84483809b07da1064261891d0e0e0f82261c2cb098624a41fc884289870d7448b84c312461304127887d10ce23aa1aec3bb06b9130e3c7881f1085115626084550d0110961b083ed084a0b9c17584d5084e1eec438885b0f7e106448384c311f21a4449185e112520f8415b8e1f123a12fc34e8903233e560446f45e189aa0b9c17584270f7621c426188f90d22248c46984f9097e240c00787ca8b5f13442d5449b89e207da212c2e705d6135421387bb10e2216c3f180d30936037c1388425097e130448388f91206248cb3a8d6d122e16bc48e436186c20fb604b891086c3178426f82e5097a1ac41b083ed1c010d862f086b1097a137c1eb8419012e0d8424283ed1c210d862f086b1097a137c173836107db13e417282eb05ce21b44378853109e109c05e83ec86c3381c1b08e108d6312f426f873905d60ba4a1245e18bc2025c17582e71222) (ReplayFast.packedGroup 6 0x284c2958a008d6b0ecc29180910d6a11ec44481d70c6e1e4c6b684bf12f6136427d853d247a4cc42308c9e92f71e4c6b68a67097e18dc26b84fb10da4a4c49592f70c362d9c230925e8d6b148c048892103ae03ac4bb846b01d625ec35a492b925632c24bdc0eb0c6e492c27e886d2526406430d896d14ce030cad54977897e135c27d886d25264a344bd897712fe2c54a4e8cb492ff12fc295885516e525f6530862115c125ee5b692f7195d25de30d896d1dce32d24b8c4d7040525b630b8b188d6b13f4436928d25261ad4530492ba5ee2dba490c2e301211ad697b925916dd148e1d98889012213b42d79667101612fc35a846108d657ec2918d288d6b0244100c4ed0f020b1c3ba923d086e075c2768781058e1dd4372856b094a4b742c185af10160a9439d893f0fe2147c2ec96870d6a0a4c10085a6911303ac04843db876a0f6a2e8c4cf0ba115be39b88888057053c0154203897e27220fec20303f9112e225856e904f135c41348ab8f3622aa1f9c2c507e50a5e14b892a8da30ad4490460d8ef618321b0c78306c11ac636b86b08b731df4368455d859216e209ec2c90279143e2ae850e8a2f1dec28b496989c225c21cdc33f07350dbe230966482530acc15a8b1481ef0ac4545409192da04a407b836f12d20edc26b8c8512ee25ec5a292f703da4a4c6be886d01221a0c6bc497b990a24546be883f039e30ca2bcc4c10af125e697b9293102a1dc4b0740f781ee4fe24bac07329a1138e3be828309c51b7e230968489c70aa44b78135093e1d542fb819b0a9a517207bc96d12d204a407b84e307762ae452c8abf107e073c52044e3922a0eec55c40f789c625b44b486df0ee258344ba84d701ee2aea3b8c29b15791b7e271896d12d21b7c15982b10ee11b7eb0684d7157a2aec2bcc29b01ed138e4b68969025225dc489897508f60eec55c84e30f1e16ec36f9619049e338c6318ce708c215e24bbc96d12a225a24bac2b3056e326a2f5c7830bd604424b9c46b289525be15481350ead25b61d981288dbf1a7caa78df10e521b7c0cd496b87762a724b4c12907662a522f5c3610c4617aa4b3cae7146a293c5488a7d2a2e043c0f082a72aa1258e51a8a4f11ba2a4229ec53d10d91e76159879c92534d0498948378bce1d9a094c12927f1099e15f8928825304a4133883712c6259c64d8c99125a136427d825d10f2325c3df824f07d2318c2158c6a92cf135c4b3896909f61304621883f1b6125a64368879251a1efc92c86491889259e26b960d09f621b4946925904b2071c5f04963906e04a41338963193224b426b84fb10f21efc1f487718ee231aa4b1c8370252099c26b960d09f621e43df93131579257e14c943c8f3b17a43ce483784ce04a425f84d7139221e43df9563106e4c4c48ec243151d20de53283e914a5192615995808253192413384ef106e29640948a41107e2afa094cabf0c424964b1888d12c3220f427e824f08d629bc0948aba906f1924133891d106e093c528825d0486298c2158a52906f0acc25f84d7106e272443c87bf2b02293a48ec64904ce073c25f84d7139221b4946891d12a612fc41b824f14fa10ac4adc2431521254e53095b914cd247625f825d1239254612e8aba929f0974531464984ce244cab1825d09ef090c54643db8c361922133c26714a90e1648a84d7153a2a844138a3c84cf25444a78a951ab6099c230838509ae257a1c2c44906ea135c27786db04d618544e4886d25be0eac18d843d07962a5a133cd5b04ce135c4ad84f684cf135c27b886d25be0dd427789150db609ac30a83ab0636099c1e594cc84cf13dc437929710722a745508a972622178c1339369070a0f6c2d04951952a29544a7895112a6135c6ad84f712c321bc94b96571541254626b894f1ab625444afc9c912b721b49469259154525464a781cf09e61eac4a8895388d62a7a4a7ca9514aa254c4ad878f2ac629fc4a7823f14d5256e4a98913097e2a742958aa292a729544a984bf04362a8a4a9c95b12a5257615486a90ea9256e54f877d2352255a4a8cdf912a21c1a4a9ca9d153e12fc26b89c910e6225c30d864912a628f2324c5e70c91256697195a892a7558c4a94957849629fa4a9c24b04be071c5d3421b8582086a271c47509c659b24a8c4372479253e6f8954f0d3e17dc2f6819b084a16b43954825904a49624a6cc5b0bc6317a4a5d54f0d4601424a4cf2124a1224630c8890928f150414841918aee06422b8d1a90ae21634a9d8b7c928b007c816494388d611846cf4941a69631c249fc637103a52c249ec6ef10d11ade57486b7170924ee235846117c924e62769514926f0dc41b5855326d924d6061915c8b9714842e5468194c629943408a5092631184561479f8292056462a470d92621e7c38643e3926a24c449b814d1f420f8c7ee49379f920f8c7cf493582b2054c8bf93e322f124ce2308d7e92631e7c7f140bda256403c05e915c925f127c37892f3087924b626084bf193124ae14f8aa0869f0d6c1a78ff28bd70be42f5467f8cfe2a7a494c0731221249e1e0852a92471fcc942440d8d3e248c2064925854e4aa2491d5ad26a523fe9db93528b1316242be83708d5b1ab447f4603879610f402c93ca8bd711d436d87830e5216ec048412988ea553c1e595a90bd6180c190812892430adc1588b38923f)) (q (ReplayFast.packedGroup 6 0x387c436928d130a09644c7899383722e2a4c7c1b714b926162988acc8ccf24f4279826f05ae073c3d380910cce261245cc8b90801199e333898d838e09645194667897e115c70f866710f126164c2956b097e20a46e9498589b212fc40a881b251a20f4b1d8e1f1d761aec2249411113a23c249ec26f0122093c49e8985097e20a453b4985839e12fc22b8e1f10f21efc12c8a390c9229440dd8a1e927b093c5394133826618543b348898d9a5202137c93d04de2224551497f8d3e045cad681c9051a516a444c09101d606fc25f8ad311120f0453388d9130922265b788d9196109be49e809111122a6425f84d908ae13e443692df251a21bc54e83c104dd2226075897f037e12fc4968a13078222224bfc4bf159a0f042958421837e2972137c73906ea185c95a94470756108413787d492bf1ad4988493d838624f21d6ca4b075a2b8a49ec4bf012224f40758aa31532295422b85ce927b12fc0eb8aa31532281c496c2c313b50076b36801d0bee17b40e445bd8e6208cc11885bd0b5a0512495ca63159e285446cc2bf13b518ce26b86328fef09641278b9a812302443fb892b2ac6090c54147f781221fdc54a47938f261b0a34ac695259e0672048c3b301210e162f38d72812324b44bf892b0122558c1c2893d122606e4b02824312be135c46c8a8e92bf308c60f84d722e924f61c2892b2ac624f44c4825d09ae080c43c87bf12be2a324c4c25d14950e16495809101d624b41c2898902fa135c1018873112e23f60dd88fc870b24ac04880eb12fe244c0dc8384931324ac075893d147925fe4959563125a25fc4c483c11317090c5454989812224ac4bf81b92ac6256cab184bf09b20adc27d88790f7e090c4c1d581147525fe1d9892b01d62a8c495892d01d6558c25f84d909f621b49468a7f285e2a724bbc15510f125ce12e8ae492830adcac0493d83720242496c1c3012124ae3fb93f8924328eca468a8e91fb2a7c51e8a9d0766223451148f987fe1ace12986b2911b179c43548118112040488747f7837e024207dc61b01f51a061d68a4889eb0ae4a50446788ce13d2138c86d252609c2326c5e723dd15c62f48de089ff29bc11f8a8284031a04b0640df89ae0a8422f40919242037c048864d0402325464d84d70776202c64b967910da21bc949929709fe31ac075934b162113fe4058c97192a599c3778939193252944138c63180e071c49542018c9a248406f8091040212ec26084ff01d6123c25d84930776186c2ab8b5d0ad657fa27fcdab0ad636b2100c64d1242037c0488201101636b4942886d25264bdc2b842018122037c49084ff0fee03ac326892101be02445ac8b5b111a2d7423582008fef03ac5ab882703962c1227fc2bf00e62444a68846b09fd193649080df012220443fb8c950c9a324c6b6892c8c9b3b9c32647f7902202443fb81ed01d623e46b695fe8fef037c4908621058202440f687f7253922361dd8b569023248406f80911022325464b83bb2cf221b4946947f0c99204692c81ed11a220f43fb84fd08d603ac5ac47f7877603ac5ab47f38c3225ca340cd6d2c3119360758b108ae303ac5ae45238c420edc94e44438c4225ca06fc3b301bd0ef623584611899086e2358a4a81bf086c06f888d0121086e04883bd1016037c07584bf043628621dec3bd124202440e581d101be03ac221826784ce13f2221c86f10e64a5c44b8a1313fa1a04326859b16e25234583426788d6285206fc571077a12fc04884db09f621b44379293252e099c06f880b08f6072c0e884432b56026c3fb8270888732dca468c0c84e34d2c52940df84ce12fc26d84fb10da4a4c49085230fe6112425f84db09f621b447e84ed12721bbc30a92df2526034c1ba83ab063610f422183c70136204413880de91fb036c23589768a47099c25f84db09f621bc94b83bd0122072c29188fd291a5a1460145238122148c17191a88a4702441de892104ce036c29147f78dc61fdc9ed47f389b611ac4a045718ae202443f9888d81d628022b8c0910ae21fcc4058a670fe6223425f84db09f621b4949893c911b12fc26d84fb10da4a3472086bb252656ac04d8091077a1fcc0eb853f09b62984532888d14a124f6a8f8a528fe702442b8880b097e1fcc0eb8267127a14ac075897e84cf12fc133493d81d611a45a8492183ae02423f9c0910ae2202c07581d70fe6261247ed68518e51ade2358469169915c604881d7097e0244490893d0d6e260cb0082c70ae11ade4c4893d0122248407583bd11fa13b496e861503961adc3f98a130d021d9a3f9c7f309f91ade27e86b7048e294a47ec9890122248407584bf130a23f425f968514a52626048892101d60ef425f91a91306261429188fd91fa5842291c4fd10de4a5c43682c5130a148c0e0c1c114cd261e2a08347052126164448a18927b074404846b790da4a4c35b492b858e24f4a2d89278b0e051235ac29f14051a062f185e71611148e25f8680877b02440eb86b50a4612fc04883bd1ada24ac4998905124e11a42308c86926711a449943bd8d6a148c25f892b077a260eb12964705824a7423481bc877b0ef41e0846b1b2125fe2348b4a925702441d9892b01d625fc53084fd10da4a344c0d47f140125fe29e84fc9257148c04880eb076613f443692931256299c42a8a1892f74bdc50c4889897e) (ReplayFast.packedGroup 6 0x4be154869f1be207842fb85ed2aee07244634117854e035416581e128f656b410694f5022e07f40e488b880e313542c7400d84de04bc099877b00e2003425f809104e20a6413195c5234e185410184d508ae13e443c87bf0c9250f40db8a8b076620da101ca8709ae25dc1014271897e29141d9896913fe57140bbc243147504ce038800d01220fb425f84d508ae13e443c87bf131219244a7825904ba06ec518412f80e2003413784bf01225814097827109aa115c27c886d10de21e494992970f7e593c3ce943d1242549c36e8783097e13e443792972c0a21e43df943d12420ecc0bb918d107609645268a65146619340994271948a09c456841b79c2e1e0ca938a52825f01c40068091025e115c12e83ac82ef1a0456f412f89ae080c43792970cce297447e960518a646340e18acc80e30244137800d02ee09cc038877b11ce12fc22b84d509f221b4949964f10de213c1558259049e090c09782d32b8a145c534412f941a280c502810f13f901c6048826f001a05dc0e7827300e2253c12c825d036e28c2038c4bf08ae135427c886d10e6225c96f8801056609641d98375084220ec30d88db250609743b3824304ca0eac038853b03460c74097442184ba2b72139c3ed130a09cc16995c50a2e23a2139c4d704e6080a1f6c25d159d05de006809102ee073c4c681b9097e135414d918d0f6e29821e0c2a72671098e00682d727f105de0dc84d7040621e43df81c714ba09649898bee822b00443834103903a18d42c38868801b0454137809107da098c2108a99097e135422b84f910e6225c43688530a360aa451e8929153a0f040068a7f0142092c54f877b028637e40818a96801b179c15482d301aa1cf40f095c526722a7c4358a23111a0f6c52a817727fe157414686ed0019223671e83db14a9146e25f888c8843098c9fc4271a91a231441e897084c703ac13783ed022a024421082630f02207c22b84f303ae09c450983c1247a121ca778df1093a17743b386150a3509c62798457097e135427c809f11b21e0440f82e922de121c11081bf04e10ba615180b706fe07840e895b084c7075c25f845709aa13e443792970f3a06fc25f89db04c6236426a82e88843024421048fda91a2b4246ec33328e10fb608a826f01220fb407588dd153228f425f84d508ae13e4436885312522a742f383c110e6225c47e877b25ca469a47ec4bf09aa115c27c8873112e28f4436885312522a741ed88fd14a924a626a877d050637e48d386bb0b061c1c04d92ab152e194c08e43ed89e60fb407848dd897e2a64446c4d508ae258427c43ed822a09bc04881d707da108425f845709aa13e4439889710de213c46e888d125206fc1388a00925335b41529505037e19ec52895e314b5223621084bf08ae135427c8873112e23740df8873112e12fc49581d11119237625f88d913fe0f6c509488d94c228dc50e83b311190fb604881d70842135425f83ed11b2276c13181bf05d1108626b820304e610823cec9ff291a285a139c86d252609ca08ac115039629fc0e386b3848e288a2f9c1850abd145e153873d0ef61a7c6f894370be6145a1f6c4bf08ae135427c886f252e284c4af8a1684e74bdc507411584de1cf4279827303c204540df887f01e104560e5827301222a640f082a704de0b3408a822107da0354a7a86b3153e1d1612f8a228d67078416686b2822b073c25f845709aa13e4437929703c20a9c1f68115153a2a842f195510e890fb625f83ec822b1cf4153933902e6045414687068d673d6c09a86ed02724c5a174ca65231a2982139c1b904de12fc17484d508ae13e4437929703960fb435995c504e6549a359c6b3038e0ffa174c09105d1100603995f484e71e0c5358a9d04e62a821f6ca0711b22952174c1cb1531043e0f0810f041655fc7ad426f87da09bc4ad809104de0fb43ce84bf15a6135422b84f910da21bc43c9293252e1efcb278a19149e52343248ae714ce1cec20081e105524ce40bb825d04b22b9451a869f05d238f23dbc4d508ae24a427c479d92b6100456984bf09aa115c10b817d04b21e744b189728f3b13e412c886f252e07bc0be89668a57078416580d50f6e05cc15394f512fd10061278a7c87db09bc3ce852b127a024425f84571c3e21e43df887d0d9a0adc4c184bf08ae387c43c87bf056e264cac081e1097e115c43e86bb125a265446e873b0552263c34f95ad13fe28dc20083ed2671265625f84571c3e21b494685311491264e25f84571c3e21e43df82b72b02078425f845710fa1aec27988dd0552263c34f878f2b5a083440f872d0e56520c242498f897e115c43e86c11495237615b84bf08ae387c43c87bf2c0a0b623cec52b04de02443ce881b107a1364101479d856e56045224667948a1e74568452b927a09bc048866711ba14ac25f845710fa1b344c782590372071c5c2498f897e115c43e86c10d9a387c4c7886d251a096429881c71761263ea878a8c8a57073c25f8acd078214ac4c2c1b914b92376333893d04de02440e784bf130a115c70f886d251a21f436082d704b2263c298899311ba06e450e499388ae1cec27987a9103e121c7a288b314c5263e25f845710fa1b0456e88dd145d26160e784bf131e11ac4c28259132606dc46e8ca4930b078426c8259130a234441e8ebb11e22fac3558f5a931f))) (q (q (ReplayFast.packedGroup 6 0x502cb2844c780b202d216fcf89073e3f2a0bcc179019a033c7d74179a26e032480f4127aa1217cc486407d80fa4e22057c17901d602bc0bc82df024e131c295951a898f544c16fc1c7015d05e605781cb01e1026625284ad01320b7a093c0af0396134208ac25b0a75038e0bc8574815f02bc0eb80e3022a090c54d4115815e131c0928a8881c702bc0eb8127153502ee3be80bb0552469c07186270229152616186c10a2913d6269878f0bf61d4c347950104ee573414181f32aba0142271d4f707220b843ba44d194ea093c54d44c7815e075c54d84c704b2093c5ce44c783aa02ba0d3c2c1034d02be0578ad488170784b1085c32aa615f44344375a97a01641b54287865a099669781b482db538cb1b827e815f05b407580ae811f1a7423a83cb011d087e0e884d082db05b452340af815e2a6a0b6ca11015e07d40df8a9a815f2b545239511050e087c057816d05ae2adc0d28d0a843f02bca88826506ea205456d8a5f043e2a22165c6ab2b25099613284d3139a13c406a873b05961dec489800f1bf2469cae6858303e61fc41bb875308161c1a165c0af29a509960b68ab6815f27340b68ab7015e544414382cb01aa13c413282a903c24f649ff83db0c020f860d6838c87b7134cb1f85750d5218bc1c6426591c633e2057c9cd015e5444ab18264815f2734278816d156e134c16580d50e760f6c15481e127b2502425c82e70e0e02bc05283d52b521a9c2f8818100a24fac2c3823087b7571467c438785525a042ed4375aba65602132cadb04ca137c565436589e217c43008181071a37e413f874f28390b9e9f782e685cb0e441c9830d06f20082143d28b15b5099656d884314bd088e11185f10c02246c2a6869705c9088e269963f270615d4354862f0acd0886300836481bb01cc30d80dd100a4ea20facd3514bd0696168877b2b9a0694143827903ea09fc0bc805083eb1dec347932e834b149c31788e4830317c430081f482db05b456a416f82d619243ff818082db291c2f3816d295a2b6a0b6c12702da090c544416d8442093c53a412fa87e0f6a093c25d15ad026604c8774824b1e3c09740e38efa0f8427140bb85061df411180bb0dda13d203cc29b108500c63a79576800f186c1da83750bc6131c39b80d309ca0afc2e6902f10822114132816d02de20e494b87d50fc6201c1c394550e9a038c0d280310a9219a403c8125024e001a30cc1db1019177e16695dc8b5f0b3498b945b124e1de22c7c6170bbd15be30c85de885b1ddc3ba93ef0b06207437c842d299114ce15485328abb1e0ca4844138992104a2adc7e30add14ee7b481928a37480491b8351202113fe2a08dcf005e39f225fc149202a0574920440d86e615fc1b543ed8f0a52d2137c6db0e1d04566fc81150df100362068201001a090c54a420181d60ecc15e81890f02207cb0c8201001a0244541826f08ae0fb2137c26f16a90af625f960d057a00342068abd00e221e43df800d07d22a52206c00d04022a0a1f6d68514150aee15d84912d090ece100800d09fd09c6050809f1659088e3be828312de14741f641a98f0e1b7435c81a90bb2040a100c189001a0ecc10095c504e2088c20644f58dce07d40cd895c84471cf415493390f02088c6fc85d90dda07d409a895d0ab634ba138c3b303120804ae284f1001a09c4206cabb04ba2a52138c189001a024427987810b5e250c2438093227229bc0448ab284030ecc279820101e20624110800d012213cc3c0881f0396250c24382e92a5d08060068091156a282c537824f152a09c41008257157509c6537824f04e22a521f6c62708110ece0c4873d001a0244b0682bd156a01c4436886f10f24a4c94b87bf157a2a54b278a0b01aa0ecc1f68ab9033a4c4c52088b314b10fb6006818901220af455a8a952c1a01c443692932c9e282c8ca8950836f1e0c0db43ab8dba4fac419858703c20354166873d02e10af6075960d0122003455a8a0b04e323640df8a58831306240068abe831309c41d58189001a024427a8a8304e7115c26c82bd0d9a0fb42488e028313146c29d8457075609cc39d8271001a157406a82cb0b1e0aa40f0933903122a54b0c840d10ce21f22c7c00d07662a522aeca0b110a2a5229dc3ab04e609c400684f30f522ae429d881f2c3201c4436928d15761b0495a453b952a2aec1288a6e8a370eac138800d012213d66d08d5311be20a20c4d5a90d5617541068189253d134626886ab2b650eae0758271001a12fc55c84f504020eaa27ac92d00e221b49468531037e2c42139d60d01220034138827309ea115c28d8abd0a761ef454a453b9aae1dc445b451b81d609ca27acda11b4603ac3de8d5284e758340068273097f00340488ab485770aec362849887db38ec0508888875b11ac3dc4271801a09c41d6960d2c320ecc40f878f12a10ece1278a6e875b09c40068091075a2ad455f845710fa1b043668abb1506093c3c78a6f2a1e04ba1d6cab5157e2af422b801684e309c400680eb152909c6138800d075a09cc1008a94875b09c40068abf07572aecab78a0a84e72afc4968a0a84e3024400681d71aa509be36f8d9a84c7186c27a42038d7220cc49383f8822b469c311862b1bf20b4c06a873d0cda19d44aa8293022a05ea0dbc1e1059a1b74a70941b10be188c31386d5090a16f2099d3890421) (ReplayFast.packedGroup 6 0x3ac153800d01be05d43d5837909e60b4c15381750f56049c00640df89ee1eac08b40bb81d600640e781c707561acc53f4019801a03ac27982d70886558c00c80bb01be0f7c0a095a90bba138a0a0d5b7099e03ac3d591a70c560b9206fc4f105ce03acab181e105a61cf406a84670552134c14181730e0d02ee0068141017603ac06f44e3953a12d61dd861b0ecd110e16b80eb12ae2a7a06fcaa1147a2a7c06f8a9685af03ac16b8443232a119a221c0eb05ae110c233caa1153a03ec51e444390ee003407584f3122a08642da85f903aa0e441858307277a0bc424291ad144510a605086c508510fce05086c50f8221b2081c1030bb20fca0bac2d301aa469c6fc881d0b0605d420e43b38dba16ba1b7c3b715250bce00780eb03122a8c27982f306de0af454f8a97097a0b04221436f89a62a8c16086672d022a742ee8eb285e7062455182c1154213041d98a9f05e61fcc54e42f3953e11ac2608aa30582073c51e82f30d822a62179c2a10982119c54b92591196234494b883d05e60dbc33d95931525119e26c845e876713041d98a9908ae173c55143b383122a8c2338765152611a41d9446795462a5c23083b38982173a1b7c4d7076e119a141c4b52ae5025e94b86f8801f025c528825d001d023e3be808e801f025c00783b2811f469c6fc858305a60a0c35785fb09c5003e047836f0566025c306862714f229dc539800f0ef613545389503077612f414a93448c4f244c53c460d89ea29e21b7c08f012e183432884f314f20b4c70982190f060dbc31386230a4216d42fc8df90e0e0cc429684e3090a1cca306c08f012e1834328ca7b09820a6c3618a768c1b025c48a8a7886df08642fc830b0721023e0c480970c1a29e453e808f14e620fc92c8a3911a2245c41e8e0914ed023e04b8a7d0566023c538862106dd18363068a7d09b24964468883d14f629cc22b86908c1b29f426c860d24b2234441e868314e118361e58a7908ea532c1218a68811f13bc39d80d526120ddc269808f1201025e12e8096857b0aa436a4173814a54da0a0c1411bf24fac31386510aea1a64a0e4097801a025c531860d14ba135422b865b02e6298415e8a6504861a44529886f07564a5c0ce8a368cb7183452e845714ce196c53089532656382232dc667002e2992306c42b0486294a2d9cc9f1942209c604451f88ae147a0b9c4f3039e05ca28fc4691911145e22b84611939022e9e0808b01064f7a04bc25d012d0d761dd8ac2822f37e48d3858309e20b4c39e80d50cda1b94374893f038e147c0ba8707124a10ec21b893727a20e4204bc097022d0af615482d30d3e1dec28b82bc812f025c1ae85b3038e180e12c8a3089ef467c355837905a6049a1bcc6070e0e01f41c841278c0e467c06a812686bb025c16b961f01760acc5258add0c92135c30d83bb10324d1444b89590d710b5e05d82a90d3e1dec15ec755234e540c1ae40bb8c1a02ea04bc2bd054e196c169873d05ae035427983790f56469c6fc8583012e558c27b437986f213041d5898b0d8e4c4a1bcc3ab12390af615e865b0c060de2336d30906ee24fa301c2bd0c060acc34284c12c0a4c4c40b881b252e20f43a687710cda1354522968315991d3626084d70d221be43a64685ac0a2b7c56882d926823822301c4f10e7a0acc06a86db04d6581430196070eb6035439e84f104d61b6c30186850ee324c4230968314851d6eb039605056618cc563474d88ae11a45c08d848dbf118422b88f12d06311a301d3090eca11d430190ad27311a261db94b88cb7073c15e84f302e60de61bc84d7056658145718acf09822f521bcc2b32c0a2b8c26084d726861124230837915890f7e05293c086f313c439e80d526120de41ef808d0ee505ce8ca8219122a1e0c43b85210a3a147c2da85f91bf2075437a852d072215d42428f050d120bb4512411782e6045a298c4d30c0e0e1a0b9c53102e60b5c279865b0f5237a4006465b921e0032298c1cf02e50fa62988a8b1c762b320b9c17307d2003416b84f309a60e1c5278ae10bba192440c83bb0c364ae21f4c00d0cce2b920b9c17307d21364b0f884315b90fa6154869f001a1d6c2ee82b31d6620fc524417382e620fc52541738cce003208bc6df0cb62b9c57284c102e62b4c038824310de045c548417395ce13042158a9107d2206c41e81cf250a2b82033c17300cd196e36f800d131a196c14d84c10566073c56e92590c42232ca259297126211a455586f989020422334c46908ae11846cc86691bad1b7e1599605001a1b7c5268a4b149e1304310944b08d2115c2308a3f148a1d9452146df856620fc57384c12542103c26b93430cf6177422484692c36505c55846d58d56207cab887a88d9b130453d46c389ae0eec41d46c18d82380a35cc4bd15891a0626b85788ceb09cc69e41ab8dae06aa336d6052c0e4d0a2d9c2d30a2d045e2d981168cd31d946e546678f1e176e26986c282831bb437381410ae9134615f944283eb134407584d10396176c0df81f48c571fc428e92c283eb291c0fa8a108be7055c85345db89a207440eb8c388b9b0c149a783770722566c2e8457587224c6c185866e8a770d3c29d4567a34e4fac38d87aa855b06c4aa5417b82f60ab4149434f8ace0d3c28d456786920d541ab8ff686874044a5c83431ffd14eeb2f900e8a57)) (q (ReplayFast.packedGroup 6 0x48f20c0c1ef003213cc07b87ab009e121c245830503721c1c6fc8331234e0e44316862f110e21d4296404f8e0e37e419891a70c5a0b3c0ca8091086e10e42a6837b0a721ab4ad081c500460c3c027836b1b01013e6fc8707086e036c2f090eb2112483c027806300ea1f4496a845326cd03de00680f7055213cc26981a90f520af41c3875711d6121c2f890eb030204d20d4c0f7055207bc00c82cf2a061c1c0dc81a90d5656a4353816d06ca4fac05c81bb29360a1a0d4c0f703de00642798487035206de0dc870709e2134c15482cf2c7e4e0c3548697026a0f6c13f80b927d64d4c2c581b5051206ecacb41a98e0e037c154950309e20b3c3a786010be206a4107862f2a860e3405c81b6841f0aa4a81874f0c0217c40d4870701be13c416780d500a217049fe81b707c202e20dbd3d1066e2a9a0d4c70701be13c416781a92a860dc20d4c70709e20b3c02881b703ca06a206fc05901bd06de0dd9545281506a69a9820e81ef0aa439d81ef00320b3c27980910446134c3d482bd070e14c43ab85f1026a56840e280f708923604184840c81ef13cc3d480f721d6060691e817387460e7c92f8585244d03de16780912ad213cc3d4956309de03542178435091a0e2c1b6857b02e6060499884d9035203dc174928d15ba451c54541a9923235c4a5f8d0c83030eec5704173a43e0fbc872410f87964bba081c55b09a103ee290851d0df903862238fbc8037121438f86f31e0a0db41c892ed0012526a00cc0e108ae05cc0e0800f09e6003400d801901f6236426084bd021e0b1416581030cfa119a087c09f11b21304006801b0032106405b810f151e09cc573410f8f0e01cc852410385461cf40db81a881f705cc00781c101c2075c00d800d00321174038886f252e02660e583aa8037115c151841900360afc04f88d90922126435d8099058a0784165853f10d20dfc02b80b501ae082c01a88d502c2565a04cc45700360afc04f88d90922126435d84bd0982003420c84f3016e03ecb3a80990206043c33a8de2821f05d42d14103858e1e2c8b787751132122a07dc8d9098203ec081881f0f020afc70687e111a210641f48a9102ea2b92081ca8f02ea2b8a07dc2bf1c1a1f8446888d9097a130404f8457083213cc243916f01321e0407d8dc32a4a372207dc1752ade34b204ccdc702ea34aa00dc1d70396006c04c845d00e221bc94b83aa81330b8c40f401b83ae006c22180fa80370a8c26a801b098201c4437884f252e026408189ff141a2854087825f13f9040e260807110da214c0818b6304962cba081c45709aa0f2450a8429140902660ce82a108bd006e0068361142e0b1c39e82a309a61e0404c94a30206060400d4361883213cc243800d08ae135405b836106f22dc45b28b3700e20f241f9436188ae134c3c094a322de177405084b516650b2e15f841911b2027c24884990d76516cb26931681c305cc0eb81730396003c0e080e1044b283c5668d35148903ee50c8a132bf62242070c17301f6075c07081c084372a1451d8a8b044a2a02070c21b01c207b44098ae081c3072c0398091057e136c07087e111a20d84165846108d611a423383c30eca19a4a4f8d928787138c62e42cb812200641e182cb03da591a1e1c1ed11f50d8626d82bf01c21f84468929310da13dca6884fd06c249641658ab107862b8210dc1cb043513de26d80e1252621b427e83bb15bd086e40582bf09ee145c03984c10436534228bc4f7101601cc26082bf09b60384a6887db252e06742358adc89ef024427681f715be34d452644e39a6a3772237c6210c362dba1d5c3ab142503ee0b981c1001e03ec0eb880b0122006422e8a190e2a284a07dc1730382003c0eb80fb039627fa07dc46f142603ec50b446f8122134c2b58a13012211bc16595a90d6e177425a446fabf6135c50c8a0d077612f4412445f96da117c5b041a182d60682233c1ed1b950d8625e81ed15910446aa787830db60d840888623129601442da872888bb130450b4443897a28321fcd45d120d0ef62308974875727fc0ce8a1686f3130425e8b6485e71794150856e800f01cc00342e9902a21b4ac083bd08de312a16bd46d10da20ba112c45d05ad06a61fc95c3106606a4256822485cf29946b68a5a85af13040ce83c3261d0aee25e8a5a850759d400641c18382294210fc4ed0ab90706007821f02e6075c1008019057628040e0845714ba072c100801908c211a42d986a52b26295a0e0ca650982136c27c828310da0b140e042bb8402006440587870396074410182830892145c2e6851e824b543c09241b78f0646a40db421f82e6075c10f42839402299429a8a52843f003c0b98a6314020a0c10f81cb0576299210fc1cb05ce0b5c0f0821e85cf11ac16b82c503c2136c52d8a6711ee11ba16bca5322e6299a141ca010506072c15d428388d6080450084f30506299215dca610d2a28da141c2a309a61e04476856b103e4c14174848722de027c04e8c6d030214fa0bac09f08d60aea0b9c00f27f105061dd8a608033134c3c9400f81d600640078a54803303ac00c800f14d5049e06480c321fd045e7e280bf1f69037e37a93c927d502ee05d8a9c80330bcc007801881772a8451e8a9715320674967844a8033003407584f300320a9c0e780bb01be05d43d5919f0d5602ec00c81cf09e6) (q (ReplayFast.packedGroup 6 0xb3c09e813b25da176c07580f701be16dc01a8f0507221774443822f00b70a54074960700b6060443792970e960964550405b84b22a8402d8d6881bf54f406f858d024e06bc2428205047904c624285c50d4608f2093cf0506d9045e392821081d313cc1788db908ae23cc3de88f081bf0bb40d880df1f3640341d4903681bf037c91690f1075249aa06fc15d216e46741d491be812307bc00c81bb012102ee16795a1038902b60938116812307bc00c81b90082013c2ed81ef00320b3c04880ad01d255a424e80bb026606dc06dc28904f606a2056c0db015a02e49a981ac815b176c16780ad2b42071406f816d028e06d443a8287227d037e144827b2b59036e399872b086e03ec05c80de812307bc00c8041009e03ac2ed9607059e065427980bb0e2e1c9406d80912ad20bc46dc845710c61b7a048c0bb03c607bc00c81950082013c05d87170e4a036c0f780190082013c2ed8091059e03545be82051e0a19c41c893ff2b35036e06d952f0262078e02b9322817707bc00c82cf03c655a4020804f01d6176c05d41e38082013c07585db03c602ee07b82590175078e020804f0bb6078c1968731089203ac23d960701ee135c27c886d251a083c123821a841f2b9c55095b915bd078e020804f0bb6163407b41b7836a05b40a38009242606b6a19821083535884a2741338af621d489f92770c621cb41b38da881bf4d4c3da409188c20242034c0eb0f4e1a7c1c3949b0421013e02081ef003213cc075804f00d213c441981b10bbd01a60f081b90f4e0aa42698387037600c2027c1ef003206e4075804109e6013c2e3806901be21d42b340df83de0064027870703760ab403481b90082171c38381ef00320b3c06f80b929364d4c108855f0d464b0c0da40df8b8e0f74ab680aba30203da034c1ef0032013c3838041037206ec1c895a11e0a01f405580b901be04cc469806882673c14073c87b042102ae167954f07ba0714187827e80d30dc41b687232a15013e0f78019037203ac02082cf09e61e9c15484d3070e18040dd8133009e17140b682890061013e0f7801909e603ac3d384d3070e02ac09982cf008206e40dd80e70bba03ac0278069035203a4254838f28ee00241958688835302e41cb947700e905ce34f82a900621cbc14481e529c61bf42c581b4826707bc00c81bb09e603ac3d384d3070e17c415481b9008204cc48381e5006104ce27981ef00320b3c02081b901d61e9c2698387037602ac073869f06e20dcc97484b31e0a0992073c4d30d3e0aa439d8727090a00c40f281e307aa039c07484a9071e3c1409940e781aa039cabd838b06d902ae27980eb0f4e134c1c385f10c020104aa78051084a07bc00c82cf2ad213bc0dd869f055206e406a8031051205b43978435015505b62d8913f0b0206d2055c5dd09e61e9c39d847b0e4e4c9c1c5806900eb0edc484406980d2090c31240699232242c6a8404f920a351449982b71d6501060f7801903860102025c67321b50106006816d009e10640f78019059e03542798041234e37e438381ad0c5e1bd420e82a9054e012c05391a1091606a2025c4f3090e1a840d4404183de00640dd837b02da013c20c81ef00320b3c06d80d5032a13cc05580e9093a12a42558173116656841c9838f1dae012c40f93c1269e0c349ce91a109161724010925f2112409491e91b324aa010472a404b883213cc24386a122de43ac844902500960094031807500d21f420b9c41903de00640ca86f703720e4c1c78559036e207c9a7860b02e6149c10a41b788321bdc27984870d4206da055c16d009e10640f7801909e602ac40f820f03725684146808d061a029c24593ae841f02ac0b6804f083207bc00c86f70372207c06d819509e6029c8d0848b02624b4c0d440a78446029a055c16d009e10640f7801909e6121c35090eb041e02acad0822105190a1e1848390844348f43c6832b073e489a107c16d009e106435084f3090e036c0f78019032a1bdc0dbc13108321a84279848725d206a20b9c41909e64684245916f244e108c932416d801a13cc027841903de006407581bb0f561ea40b984d305520b3c38382ad036e1aacad486a7055e05b40da82892b6506de38382ad09e20aa4167820f10fe00c40db420f89a60a240f28851036a0ddc317822104fd0606225835d09f905ce39e873b0f4103de5198a2f104e286a027c0eb009d02465f38be3104e2dea027c1ef0032070c00680f7009e02440f780190372060427987ab041e43ac91e81a9050e01640b992ec850f48f487582cf01d253dc1d184b324bd083e27988eb0b9a46820c0c1ef003206e407b809109e6121c2458305099e07bc00c8181041e088e02c8305269e0e4497683770a3a182a107c2cf0d1a03a20c0c0f7012213cc243848b014f0c149a7839106ee221c305851d0a9e14b2048c4f30f5607bc00c82cf01b603540ca84ef012255a4ab180ad014e56840e281b9041e043c0dd818108764b4c0988d8112760c84184858d27ea0e42098d0eb211249948f3844500c601342bb87d30261060627987ab030236040d4420f83de006404881b909e610d40dd81810002123498484cf05ca023418683772b364b820c0c3090722563c1b6404f801a03dc0f7801909e61eac02781b90e0e37e4198818103525044628882715a106a68759227073e) (ReplayFast.packedGroup 6 0x396c2ee80a483bb1b6c0ee826a814b02340068101014a1c1a0fbc1810dfe02343ae877b043506be0468a9d001a060426d81af14aa0694550896b19ee07ce0dc8a3c835f02340d741dda61211d41bb93990b0a1fd20c0c24f04ae023454f4175a7f202360df808c821f006c4138c148133043c57f408d83ae02641528781011a003c0e0800d003207dc6f4930509da17740ba8b1f19e234d460a417588ae05d41178a7682eb12d4590408d8132023424d800c811b080404c8781054a4c1430085f109a60bac0fb84ed1bd207bc0eb822308ae05d46b6868f03e6074404981810e3a579c436899903ba4a4c046910f05da0bf20bac09904021e0415293050c0217c42ee8de908ae05d411e84b5140108f61178a6303a2095450e422f88ae0b5a0bac0990f02075c5308a1315ba292415f817525ee01cc54587df0812200c30a93a88133075c00c8099001e070453b8a03102629ea04cc099047a08bc4058a5d01d6075c4058acd1026283a117c0eb047a075c12884c1077608bc531892314290946509887115b908f604c8ad114ca03ac4058ae308d6075c11e8ade813303ac12884c100e2075c12884c104ca21bc94b819d0132072c51b409990de4a5c0eb88d90131099653088d9142509460eb8adf14ca03ac22b823d85ae285a117c89b2949040e0698102844b438c84f8423219d088e1128a5c83b718540ed42219a6a304210dc01914aa2a7c5518a6b001a37a451e8d35140e549c080c23f14fd023604695f313fe04044fe408981122a5a10cd2f718e1083e37a8df8840f28f45358101144508169a7830509020ddc17c927883c7037c1dd813308ae0f5c27e886d251a078c055925915ce35b455141e3802e18dc09980df01d6005c2798aa30f524cc2099c24f001d037e0078017049e03ac54e40a5ab6e02940d0401781be04cc00b84c10036078c0e181c111b208120f1c0df0266115c26a8017098213e443692930036593c5014017802e023c06f801b14f5005e06f813303c6006c00b820703ae3342103c0df0266130400d892d040b075c58d401788ae135426084f910da4a4c00d964f002e2c9a0f1c0df0266006c00681e3140629f453d892d0bf659b425e8a7083c7006c5018a7d2ade29e2099c0df01c7070c00740df83ae4fe407580df053e130422b84d509f221bc94b87490cf61d2c2ee81e303de003420c84f301c61e0c10c81d50b6a04cc98385630e660c2c24240e381be115407141e381be13040f181d702f624b40fcc24f140d078e07580df0982115c26a84f910da4a340e1817b049e496452a40df81be023c12781d71541023e0069675011e4fe206fc0df001a093c0eb81c583de2a8448b967b0f1e075451e8093152e04cc4088a2281bf070c06f417b849e2a8a06fc0df05062b8c573956f01d6285a06fc0df1546094457240df810205ec0e780de82f7095c41f8a9e81c7093c54f40df81be28f2040c0e314a90046008808102f506de27891a70bbe1eaa098c46f02622c4a0d7ca9d12d6248c30d849302d906b622d84288343133c17241738546102a0b6c4e50aad01beb3d806e828f0ae40d0413f88920d3a09dc03511a904ce0e795f081f70ad407d401983de0062085c49d125d01be23f884c80db152c085400380de000c036413188de25b2093c5e90709046e2f28db0821f2c844138b2481f70b0c15f8c8281ef0b0429140e381c6070205dca6715622b9c26080ba81d336540f68c8c81c7094453140df84a2292a06dc3bb142502ee15f8073076e244205cc923038102ae1738a54814f2aeca468a4a811b28dc0808a1c80eb253462240698da20b6202dc67f152d007e4a28159003e46e2025c207231501063ec810880630ddc483401b803613cc01880f08027004c025403183de06fc00c401b83de00640dc801b03de070c00c401b801a07bc00c8041003606ec05d86a5059e016c05c80310b8e1c1c15680a700d208f403a960b27d64c6431788750ae901d635286d90da61da42ba81b50f9e34ba034c5c70d4a26dc0348f05080a0842034c3910f9e02aa018c1ef0032006c02086a500b606ec05d80eb059e13cc018806901b605b42e8823d227e53cc07187a680d31a9439987a702e656a2018c1ef00320b3c00d80410d4a02ec02d80b90376120401880db286605b410894f3080a0e4202dc0e9061a02346de403183de0064167801b00821a9405d80b90376133c07584f300621e9c06f872b01f6046c1088d2f080a06d42c586fd110e0e42018c1ef00320b3c00d80410d4a02ec05c84810376133c27982a9103e56a435385f1006258bc03487cf05120794202805100ea016c97c8585036901d68c0813f10c1016e03a805a8173133c186808d0172569c20a405b80b62f22074c1e107be04ec43040df8266037a05dc475021e02ea06fd2770e55006e00681ef0032070c00d40918682488202dcba904e62f4a027c49f28c9006e02081ef00320b3c279804f00b6549c4c8943b234e37e4317827f0d460c0c0dc870701724d4ca72801b0e65016e0f78019037607bc00c84f301aa0104027809103c204ec09e842b03f2176c97680f701be04c427981ef00320354020804f012207e40f0842b027a04ec97685db01d603dc06f80e9024e2de42db80f706ce1c941c8944f0bba016a093c04109e607bc00c80d5009e02440fc81e10856))))) (q (q (q (ReplayFast.packedGroup 6 0x13a47638243117628eca8b86e32b7d0b9e1728a3d056a078c522964f0a2a1f6c35d929705ce1e6c1748c3f05d7093c51c42e9949a581426295bf0e910b9e1728a3d148a593c3ed929703c6292c2a48ded149e1f24526417783c613ac3c2949102ed025699a809485cb03bc0f142e3837e050216bc51d2b19038607080cf019a3e7208dc0430092436203ac07505ae179c08d42d78ae236b2168ca410bca2af2167ca490c9a2ae2165c37127be4ef20c4c18904ba077215ec0eb057906ce15681b3021e0f4c3cb400d801a376a0fac00d03e902be00680ae8583003459842bd801a342a15dc00d2a350ae60068d328563003465542ad801a2b6214fc00d07890a5e0068a88852b0034691428d801a34da143c00d16bd0a0e0068dbe84ff00346e04273801a2b2a135c00d1421099e0068b3e84cb00344d24255801a35ba128c00d1aa908f60068d6a845f00346244221801a2fa210dc00d171908060068b7e83f3003457a41f7801a2eba0f9c00d1779079e0068bf483c7003452341dd801a2a6a0e2c00d15b507060068aa88367003455b41a5801a29d20cec00d158106260068ad6830300345fb417f801a28b20bdc00d17b105d60068bf082ab00345f94141801a297a09fc00d195104ce0068c7c821f003456a4109801a32b207bc5cb0c21038e3c491a881bf454cb38915e81b7485c1cb915c81731bbc05c40bb8dd6541a055d12b21f603147d340a5899a1e4428640998e7e1d04028409781da026428885b7012e229c2dd848301de192c25d80a501562c2c58b8b1316222c3415887968157299452a82b514c21e5c52c40a5914e16ec04c84830c9603bc05280ab0176215406ac259153902ee95292f7252620542588a948157285c5058a131056281a052c8a70b7e16ec04c80ef014a2bec5768af710562bc2052ca2710aa28ba04cc4830f91025e3c2809705a2079a04bc8e12955025626e83c9089a0c74213408f801a212c1e2408da9ee1dd2040c5fb29ed01c602089491e421c2c93640418cf61c14790871124a5006e29d813f0036146c1a6920880370d64b1640198dae208200bc5e50bc6309a008c6210031003600d800d0386005c53b804114d600440758a028023005c03886cd00223b9c53e4071802e003403881c314ed01c600b804114d603ac00b804114d602040388a02810311842358a711ada29e2038c011002e130c53e4041802e00340dc8a39002203f453e4017801a06fc006824f0376003e1298a22801b0104006800f049e005c52a40198c2e31fa00bc00d01d6020400c800d001e093c038853d0022062400b84d9011a1124235846924b2232c94b8a9f1526071414f84c10211023627c84fd0ad20dbc0bf8a988103003407580110312006426c800d001e020492c807111a220f4127896b153213ec27e96790ad211a454f81b3152501c626c925911a220f4038408180320034008845701be04cc44884c103c62462038c683049e2a5a020c0eb0019006600680eb002200340998aa2801b010450080410032280c0208019012e1ad40408071001a023c04680970982075c04a409780820064501804103f2020403882c10082004404c8131012a1a1c22e88d101b635b441e8266812b01c41608041002204c406d929c811b093c2608b4324b203dc46580971675020602080190102280c04a8a0c810301c402080190886280c5068461049e22445038099142501c60208011143101060208071010213040e08ee714c2075c1278a54810301c4020800d011a299405296752cf60202052c04100e202341eb81c114c205044c088d1107a59e412780ab14c5023615d81c114ca093c7738a5505062982038c08d008307b40528017001a01c426087430032004406a8a7d15a602ec4bd829f08e6010206ac01900e2130400880d5012a2b2206ac2bf00220ef467740a580e21304008892315c101c60f68019001a00445738a7d00e259d40bd407180222b9c038800d15c2029457295d71a6a293a052c011014a2b82038c011057e01c4b0d897481330a0c50b408f898213641d6408d8022299a038c011097a2b22008c01b00e2004407180710386023c03880170022070404682b301322c9458f84c10536035459185eb0c662c7206ac011038202640478b25011a0acc3404099811a023c0388017002202641778cf50486087c661409989b602341598011013215e453c40b98162110204cc08d011e004412e8cfe811b023c03880170022023458d8ccf19921304200846b08c233342f58cc6811f023c038c01b002229dc0ba80d50172004404686cd03024ec40d28071250a209c43c8155181d01c605c80d502ea00443668181034a0264ab1810f00e221bc94b819d14710696008825903762e8a04cc6cd013229ec15a9683147106060dc80b882eb02e406a800d034a004412e8a7881ab00440468a6a8173004400c800f140602e400c801103820ebc53b40b980220704007808d01aa003400c8ccb163605d466784c1017105d64b2822081ab00440e0800f011a00646658b1b199a029623582d6802302940e18181001a029427a878303de023439e817501aa0b4c7098915232a37e43838623039e0042052c24f014906be16984f101aa1cf40ee40a5801a06040468a9d014a0694550882703e5029604681af140e2a740fb82971542025454b896b09ae) (ReplayFast.packedGroup 6 0x17240f3413f84720dc200fc4cb041e398400f823906e2142c8ce922d243e48cc0b886430775007e730837b02fa172409f850b003e084c10d8a2504a30d64916413f8b9239841bd817d027e079e109821b012228920b8d00d02ba48b2024c1b9039e0034265820f038e01240b885c903ce54fc1cf81590291079e12881e7097d09461cf839d1f2d04fe2e48e61027e0942132c015067e406a128c637097e02340de401f8b92142c00f41719cc208e41b8850b04a205c41cf814902ba49120b8d0f102ba42da024ce6102fa05c411c83710092142c12842558b4a22a2128d019073e3e6a11cd5530912089e18393ac80930ccc265837b0092083c4a388c90291083e74e85870c6a175c1c94049809207cc1cf839d216243bc1488e9d0a8e43b20f9d06520fe437403080630f5d05c6730837b02fa1724512810906820d1c046850b2489042611e8227073e4042000c37b001a073c0e381b902fa04242e480011cc205c40f98a250656083c10d8239047b3e4419f8f948473089c8088f851fa20cf4477901b0a96100c8154227867e052416d8f828437400c7c08f8f05b63f2a107c32b041e084c0488359065a100c8cb90d311de152c91542138292486486782db20e9083e1078341068e4372107c39f0292261c1d4924083e705c473085c9027e12fc0a481f302ba48641d490dc83e739847ff81e787523e420bdcf97073a3e3a0bac39f0746401a0b8d3ef1d3a161c2ba413f8b923984a9f839f02bd00060e781c7001a04242e49181000104ce1cf90a682473e541cf900281af05248ea95eb1fc10056046809106aa0cf48014001839e071c00681090396000400a839081230d641ab8090802b0ffc15386e12cb900060e781c7001a042407681b9039617740c78607075600041459363005a0054a6a8403080a084c1ff40018396073c30381c7001a042400081b901da0eac2e480d7024604cc18f838c82670a0426584eb0266006c285842c82670e241fe838b07f608441e6412383c20ffa06bc1cb039e071c00681090002063c0c380ed03720a4c06b82cd071d035e0c781cb039e181c0e3800d021200040c38293037203b41d585c901ae0b5419584eb061a0e241c59309079e046e05b805d0255042623e830505e2174206bc607031e061c00680ed039e071c0dc81cb07561724000829305aa035c1c4801b08e2142c18740d7801a06e40e580ed031e061c0e7860700020a4c16a84eb038e17242fa860509964b6cb2e85250a1e12e41fa8071146100562fa8605031e072c145828501ae12dc9b1934f061a04ac00a965d0459005602c8239002a499a03cc29b069d003605781cf038e072c03c87ab02120aec00681cb299e07d405781cf038e06e445e81b70bbe061ca7b817a8213072c05781cf00f21eac00681c703721db40fa83b3057502361a194b906b60d1490c4079801a07d415381cf037201e40848f330236048c0f082cd117a53d40c3881d0119048e0e381cb0575046e0848f330372073c00681f5054e071c0e5817b1bf20b4c38393f7024653d2084c1331f36413473481b9039e4ee400681f5038e072c0be8109023642dc0c288bd0575046e86c8341023600940f7813f29da51aa09fc14f02ba431c878944d04064f82099c39f0396003408480f11e2e003439e81f5039e071c0e58df905a61c1c2c181710247089c15d4109841e03c203cc00d039617fa006c1cb01e2072c05781cf037218dc00687a721ee0bac0848133073e01e49194109839606e40e780af05d618dc00687a721ee0e7c9198079056204fcace810880f3072c0dc81c7039e02bc1758637001a1e9c87b8079206e3dcc84881f51cc247cc091814f02ae46fc181818d030a0bfc93a83c107220e0414a407983e6086c0f3817503020e8403c417b815e08f412c81f9043605d442a817a847b07cc11e826504aa04cc1288266877b2efc30d8b8687772e3c3108bfc876f025cade870e875f4ee41d6d3e1012e43ca0f1c1e307572ed45c48bd105de2bba17cc1511fa9004617c80111ae90d765c7835d17f50e3e1c6825d14610e365768b8703da2f0a1c3c31f11ad057e1c38fcb02be465a1c3c15b02b2400a1c2c41b04390cae19589090caa14121bccfa31f4e0d2c7d5436f84b2097c1238d0e86cb0d9c9c8436184e202745aa4113822609641238d06863f097412c8243176504ee18f813a800f281c52a8a2311ea001c54a435d85de4c4c4608b6e869f2f1c258433784ba2fe2196cf85068241da195c90906560d3419a900286573fdc1a091f8861f0c5c9a686088607003431b926a85fb49d4935864524950946003825085f3004430d8c8285e3103498e837285d71e9c006863724950ba62108a9c85cf132432542e5842a499c2c2870e84771ce443241438f22050a10fc3b92b72224c94141e381da07020bbc2b52929025604a89ff01da078a04ac1e3012a03bc51e409584ba292c0bb8a4f05d6025452484e703c630fcb028843048628dc51d87cb04b2286a0bbc25d02ee292a04ac21f05ca28f40f18479090611fc5228a3f1486027c04a964e843f0b9451e81e3043e290c264823b14961e6c24b8a450c96293cb2787e111a2093c7208a390d76227211dc2e504ba28f210fc2e5147a262417382e5147a078c3cd8497093e12ec2668a4d05d2293c10f8111147608ec51c42e983c6)) (q (ReplayFast.packedGroup 6 0x3240668fce803f021c2a5810d03f600cc3f587ed114608dc34583e5003e008480083a9203d0086021815900c1007e73082ff07c63fd403190708007003400086ff099603b40e781c70372072c0be8003003e398417f857f000a0e4496d82050dd20ccc04b8483095e12a4332850d0e361c84a2e8093004200ac02e8dc52152023c85c405da126023c84a402ba16a023c86240219f1a3e646e28f86803f072c0dc81c7039e0034000800302fa00841c88605008e0e444cc80ed0056120c72f801f1f223e3c7cb8f8d066a06f2015c391133203b41b58e5f0056007e00f80f280573e447cb8f8d1f260d240de40218372071c0e7800d0002000c2a980470c6e00840bd8f90804306e40e781c7001a00040e580ed0006154c023863710ba0d7c03384cb02fa00ac03284830b620c244838665020a1b5c38d8425211a0b5405b850d00ba53dc0108187031e576a082c6370dfe03cc8468145042e4f6c08290d721aa434484e841f0439041631b810521ea014c8514105843a0e7411240f38c6e098404782850291023e014814f04ea1f141c692cd049e0412032c63703c617140de85810f49011e1d683b6805700ac867835721a20d9486c402b86820d1486d836521c9007e199837b0722397c00f83410676432a00fd0ab2176433c01590c8800b0bfc70d839080070dec0be800302923e4482290dd005205742a087ad26be00143f6823700c20ccc10d834708f2084c1cb92671cc205c2001c4cb06f605f40018e61041e007c0bd8065008e0e748774047808e05744644047928e011a032d0d32156410c0ae81f2803f007c1ac834121a5007e11e8f8e8007000c128801f1f26142c7cd401f86b2439c28590f0800708e41bd817d008e000c7c590c103e64102001c2390dfe05f400f8002808f1bfc858808f0c8642cc85b87850c6d007e1bd817d005209d43e292cd01e6079a001cf891ef613fc7ca400186f6003407681cf038e06e40e5817d0002007c0848333044e041c0018f911f163e247bd802f008e08e47ca854101e615b43d687e50fd20014032863910922334096829f042e57b412240479f22071c0cc93e102f5000e08381cb0372071c0e7800d01da000400f810906660dec0be8003029242f409190448007041c00681cb0372071c0e780ed0002007c084822706660dec0be80030332170c9f085650afa011c142814f04c31fe485d404784c2011c142c8bf2155011e012833306f605f475f8047219a435487a8367248e43a2023c39d2176011c13a87c302be18e493d4261a0860e7482540038472079c0019041207e09d401487e6800707cc8538047000651aa0f9c0250a8203cc3d687ed000a51d20f3d0c1209242c4091c27500071f143e68002820f00340e581b9038e073c0768001003e0424113833306f605f4083812303ce07cc13083710a160bb4031839f20ed09869f0839f050a00a4130806320da514483c428587464662130c14f074647320f9c043029241940f993e104c2053c8e483a923b1098603087c5259a104408241e78246010c0e581b9038e073c00680ed0002007c084810706660dec0be819903ce07ce06b81f283cf132c035817d06660dec0f383a323d5079e1d18175a11646dc0a780628247072c0dc81c7039e00340768001003e0424083837b02fa079c1308123033240447c288ef0746151c8148513204d048e113828502ea048a142c2852021098600681cb0372071c0e780ed0002007c084822704c2035c0cc8285a7c23ffc1d4901484c3007c8c081cb0372071c0e7800d01da000400f8109044e06640bad3e102e9089e30282268333073c0e3819883cf071c0e781491fa20b7c0ccc57f05fe170c3028390820f132c0be8591004e4604024c37b0092052416f83a31faa01ae9dc93ef0a2616143378392809315044778f7f00924d7c083803303de024c7be40498ada01343f28639025a01cc4fe402786660dec0be80430092009c2a08260804f0ccc1bd817d02920e54031906120be0c1c1848027073e418a013c17d06f6018c71884cb00d6009c1d1905120d201fc28c93ef0b0a240c028406b85f651443e390691092144c14f864520cd018e0218063004a1ebca3540498b22035c0ae815720be018c012806b0f9a211c1cf829f00920e8c3228285230904262e4810903ce06648c08a24850b144c07c423984723e54860814f216108e611c8f8b02a23e2211cc15d0be506660cc85c9047209561288f9306b2439a128c35706aa3e5211cc1990b92460409f41998b920dec0be814901ae289400d821b047215044778f8306b641f20c8c19903220f6211cc37b02fa41fc47785390a8e152c9e8923f2486002430395fd2601086e7c890dd06b6436a0f3c1090b9205f42858317271a0bb4512815f077205240f381711f21079e1dc9245032306642cc8073172105c685e90dd213e438c2a0819082bf0cdc5df413f877204ce1ec8af6821317241bd817d0266142c1768a250212084c128821a821304241a38341248904ce2e4813f026628940848091011904ce06b815f026605c40a7839f218105c61cf90b0826705740ab813282bf0b7c0918151073e3e2a09fc5c902e2035c024876305bd012602491cb029e465a024c15d02ae45ea00fc00d09960dec0e781c7037205f4730820f0092007c27582550a1604fc2e4815f02e3) (q (ReplayFast.packedGroup 6 0x71c01e80210a16006407681cb000a281a00cc377096e12bc2b0818b030a00d409d93fd052607f402881ff2c82007c1654005801a142c0e58021000a132c000818d072612bc0e3839129ee019c140805500ba006200fc3251069006600684cb000206341c98377095e0e442b081c7007a03b40e781b90396014400c801f28b900663b582e10f46006416a405d80ba49cc54985890e5e01c454f405d810a0384985809f00ba0dc421f8d4680bb0c941938d4680ab00342858021000a132c000818d07260ddc25b84af072215840e3803d030a03b40e781b903960154104801f00ba018e31b801102f1017645e876f016e05e4ad18d4b0c3631da02ac047050219e40288049117a1e1405b95a300e23532024c72f0f45011e3b5891e803f00040c683910ac20034265839306ee01440e784b7038e00f40c281cb0d261e8c00f8a228067132c286861f08ee20d2013c48300050086002800d099600040c6839306ee12bc1c881c7007a53dc07681cf0372072c01980210b920d9c013919f0f92082401fc38f007300fc0bc4027801a132c000818d29ee0e440e781c7037203b41c984af06ee001401085c906ce143425b803d030a072c3d188bd06de00ac12e8a228043158401e804700424ef42e2847f0a1a00e40748b4a8043120c483850d03ca1a4c45a4005800206341c88561038e00f400680ed039e06e40e58333277a0abc00280210b22172417f804708fe0e341ae805d07723e4486d8345219d008601e8333277a0abc265818d07260ddc0c280030042009c0c8802b08da04fc91b40218996142c0108133032240b4934924506821904916806b24d500ae5ff8af917820bbc5c84021a1e243941ac8f9a800b071c000818d072200f419993bd055e0034265839306ee061407681cf0372072c0108003000a009c28590f10b3a0ba2013c2550435008619993bd0ac217242aa82ff008e11fc02f803f203e405419e9006800b0ccc25b803d0006001400fc8bd06dd001631b87a300be40641d1903680074ef425b8561007a015423f96410c9607f439781c905a9000600680ed039e071c0dc81cb02fa00041af8003000a007c010802709d61e1428888a9230204ca013c02706ba2efa013c637004e0e8c015839f06b2401c7ea8e6102a2058a013c14902b6018a010c37b0042009c2ce804900c7017c80840498b3a18dc015803f84b20042015d1b72052053c1a081631cc248a2013c63700a60e3402e8593027e0524477908080430ccc265837b09d61e14288864b115211e41878021027e084c1d4831d074a2e2c0b68af280431e14176401f800a000c006800106be03b40e781c70372072c00f81e30042009c27587850a2222a41764027804e01cc5a78b3b2b3a2d42013cc770d9e3242010cc8d00e62d2a00fc35f09960dec0be889f090618dc1b883731cc20c1400f802b12fa00fc01380208057035c31b837b02fa00ac1d1803fa05205d48f5402b804e190c010c2f91fd1007e31b84cb06f605f41c6835d00a6007c0138048803f40a4031908a800b000c006800106be073c0e381b903960014199801e800b00cc2c880ed0a8a0014015870f004200fc1c6835d00bb0174574821f15f90176029813f00e608d45c94053826201cc30b8b92807f014c01f40298b8a53cc014405387461e7a01fc03f02923f541a09198807f00fc0a68fe8807f053c8e6834123b1008601081e280670ebc31b40218e1e06f4010402b8b02397c2e280298aa60e42010c0210052053c8e6839f23b100a60199006804301748cc401f801a000437f84cb06f6073c0e381b902fa025c24185b10c6e081442e89070cca014c049801f05ea4b6c1b5803f09523984286871b0e4207ac0958059004200a46e291b1018e4512014cebf0e1a0304070402180423ec47cf8fa907ce3e82010c021019e4422010c1591d7d007e00085b1040a00340dc81cf012e18dc42e89070396071c265848300a6024c001837b01da05f400f80210e2e1c8428684a909d24b6c17f8065010e00ac0a2808f221a44dc8a0802902b2491a047c39f043a43ec898841f2255021e31b80f280570174047815900c6414a010c01f000216c4102800d0372073c04b863710ba241c0e581c70906089c0298093013203b40be80210056140c0438289051607a433b908d020a09e41c58192820b44447d1808f2205021e00081cb0372003407680970906089c2d88099039e18dc42e81c7120e008438d820500a6024c001837b02fa19e41e884af25b60bfc032808701e73ebc7d483851f65021e02e854b02b20a42032d1051f4a019482b4053854e0794349820c803f071c0e7800d0996000424181b9012e18dc42e890700060dec0be801f00561c8428684a925b60bfc02980c92019014e064805280bb0e7c0a440538c6e0ea4019c39f202900ae0e581c7039e00340008483044e06e404b863710ba241c33285b10132000c37f837b01da05f401085030e3607ac0158217104212bc96d82ff0066051402e805320f6466c032c15900c5014e029839f2499014e029839f22c901768048fc300a640e2019c03320120e7c80b40338066023c0a4839f233500ce8ed839f239d00ae31b885d120e05f4846802b05fe0c24af2811a8057471c8c8808f1ff50086265850d0e5a12b4a7b85290392061c0c7964a803f199437f8637003e) (ReplayFast.packedGroup 6 0x1c0c140827701421cc40b3820a814300040ec409d88c601c2048c57d0941021604280e0811f15ec266850b0aa2140423e85c10c9e1d4c08e83f7299101be03780cf1269023605e80ab0182032c7dd4089a03e3ebc0608fc08037006c1b98070810f0efc0384085817e031c0618fa8803b01c400e88ad0c2501be80780c71f75018e00680f080bf0c74038405583ea07440df82e3000200340aa820103f2202c10182bf044203740fb405386de0e1a024c05f00e100561b8801500e100de1b68086806b11fc173401f803e15d2015c49f189d00761bc801d223a0d6488f401d86a60d3489640038e86000c003939b187e03b400280b7003a07542f7802b1dd600dc0708035009100de015801d0e86001c2f78c3f012618ec455806e806b1d0c0018007000a00dc2d380e102f2018c1d883a3165616eca9f402b803a1d0c00180070bde30fc3e4800501da02dc029806f0126169c07080350762018a00ec7430006001c23f8483000a03b405b939b187e13343c7808525ae03943ab802b0e4a075c0e181d52926023402a9181234a0cac044861d16560072046c743000e30fc04940558e86001c0ea81d701da02dc02a40858e86000c003847f0906001407680b7273630fc01b878f054a024c04286630bf6096c3a881c303aa1caca5394932302015602a8112810b1d0c00387250cba228202ac399003a01260248aeb01422bca024c09f013a2eb200ec75f21f5000e3c780490bee17b40e480af099a021404680030b5a1c940cd875703d209dc118823300ae0152001c049015e00742fd808d0906096c09285fd03aa524c00281d7010a16e40e1808f065639848c0809100062eda048c9fd144628d4515823b1451023e057808d090601c2046c0490bee17b40e4878f015e133428684a70d62066c2d68730810f0cac038408581da02ba040cba5049e2f0a024c0370f1e070c057805d11424b5c0248662806f00dc05740498e4a1c5c13c82770b7900de32980811142195c3c795c7006e00143cc8373009214aa040c78f099a228434d86572b8e00dc2868005187e1bfc9a680810622075404980150c3a021a01bc0370c9e1c944504037806e194c450403783aa1e3c61f800509061a6c0428071099a194c96b939b01da120c9a686150656046413b827908fe120c43d93e506fe00dc8c08a1d012a223c4fe40879e024e6c31e8119010e0224046905906fa4152046c38307024472044cd43049e334a043d1272276442c89791210a5e0e6c7be40858d36074a00ec47f003901e69de965c80e3070403880ef152501c60388ab104862a040e080ed141207b41278a5704b229b43e58a2480e307041218a810a220974556406b85360ad4a4b964e80cf0e9c2d040658f2a1cd200ac08d002a0244132900080c70d841388d2080bb1334057405587a207ac05a40538f3616ec1b4873125f65952024c5bb0b0a0dc201ec573111500ce0448a6a80570c4412d8406804f029c57140218042455406190008043031c0678fb8803f1804120400d801a00ac1598021000e0a6c01381ef00021cdc00f80950bca05ac989840f02de215c1398297102a205c2478491092a1314017880110a64a5c0d6880d26d6077c131806c803f000404a8033000e00ac1599683015e03ac31e81b72b6e009c00f8001000e13141e9819d07be00e631581a0806700ac003829b0066123c42181c48067001c37d802b803e0502010c01f0282001c01082b30bca007c057863d2626103c0d98815091e13149468f65033a0714ab181af0579009e07581dd049e0692010c0010129007e00681bb003309640bf400d81d60772003c0af0559001627484790149000e3fb825d187e2f72000c0050032000400680ed038e06e40e58003003e001c03c885514c9007e505897914b1001e500882b142d001600c8001001a03b40e381b90396007c3c8800504b229540038a94800b0014511401f801a006400080ed038e06e400f8a27143a21544fe401f8556003426680ed0396065c0c380190002073c0e3801f09d2187c286847908ee172408a8259152a2a7c54b8a930b360bda00fc00d0032000407681b90396008400f8a5510aa2a5200fc1cb001a03b40008019003e00840dc825d15762154531402184b2281a00fc2ab001a13343ab867b01da072c00081b9187e516400f8a07049a280a00fc25914aa2a545358a99152e0afca9940198396071c0e780d5145d001e42a8a06800b09743014003800e2a82000c021001a132c000818d07260ddc0e3839129ee061407681cf0372072c001850d0066009c6f4818d07260ddc25b803d030a001431b820f103a22f42c680b7015a00ac93989aa800b00140af825904be35c2002c2fd000a22f40088259071d001618f836f0779000e010800d099600040c6839306ee12dc1c88561038e00f40c2806701da073c0dc81cb0a160064002801f000600e401fc7a305aa07240244003839606e40e381cf001a03b4000818d0722132c1c983770042142c01e801f000a12dc0c28003007322f43c2831e806b02dc59580e0800700f410485610c6e1e8c0bc80030d2604c402895a3007208741dd805302ee4a4430d829b196d007e01e8c3f233e1f241048637007d0016006850b038e00040c68391007a073c0dc81cb000a467c3e4820900c500160338001031a0e4400684cb0726)))) (q (q (ReplayFast.packedGroup 6 0x132c45380330c9606ec2ca830f0052017c8a9915701d23ee2026cfbf22c2013407480f310b24abc8ab406b8002054c00780bf0c1e106407680070a2202dc01a802f013e040c7df80cf22d6120c3d8804da29a45840838fbe806700cc05780a1006a001c3c284cb114e05041c88393277a0ddc026820f0b2e18d2026c78509d61c3c3bb87192c7100ce01a80070f0a13ac05f80010c1e132c453864b009a18ac38787770e3e0a0413b8079006d003e007802f000e00040578153006604b4035809f01fe0044a7c8aa281ff02bc00385110202056a068c0f32445003e0dd80af01a2003c53540d184b2093c50f4033805e027c0a98419015e00040038791029e057c3ae803308fe050c34e95c704ee09ec06880ff06524bf429b81b525d22a7430b90a322c60e7c8ac40ff837603fc00340d1800e054c019847f0f221a740af875d029e00bc04f80af0142004431b815901ee14dc8b6403382be053c0a98007005e02bc000803302da1124241816f0376058c1e482c30e72027c27080d306721f6c3ee884f0fae1eec068842701d60fc404a8a6b028a29520b7c449015e05bc1e4809f09c20ce43ee87bb00be109a0b6c153029e02bc0198093005e057c3ae80070f221334000816d03763d9c0b78451040e44220b7ccc704a62ee20b6c0af0066024c0b18451002218dc89b4163815e00046b08c291a6a31e20afc153005e053c0ad80af0002094c0af8d75010206ec6418d351861057e11f80af000e144453f415b815e29aa0a7c14f005d04b6550964f2526090c12788151986306428889411a0500be01780ed015e281c1278a02805f03b40578a0702a602fc0f780ed015e0004003815b0a22057c14d8a13012a28642f282b709be058c0508a01029605ac7b2818311964b4494b812d10621d2c017936a82c703b40dd825913f9057e0768a1682b703b41218a0482b31a74003879108fe53fa01ac035000d054e0768153142904560dd811482ab0004003847d0b9904460248111021640420a9c14f02a302bc54f414fac9e4a4c40a8001029b27c404a4149800202545728a3105ba06ec531414583e20a720a0c007099653dc2864069817a01a2082c105021a404a09fcc2f183609245ba413b89d24b4c457876080d3537403441338002040a076c0ed000d049e12c82431441040e16780950bce0b42077c0af00022a8400b8c2d0bca049c55c40bd85320252043c087248902ae055902680e34abc09f8071240e040c7fe4071817a01c480c405d8266001c28491a90a0e03bc07684c900ba04fc04e813b141a1b8c396867b152e2b1c25d849d093e545c45d8ec7159104fe91e920f020e409209dc109013a2b12099c007099613243d8413183c2059c0b29639046104b639b929718ae1eca095d21f242e4cec90c41258a9e00da087c111205903fe3c8800308fe1a74396873324c615f4182802881e3133c2d540e189d211e4b3140b5802a00dc23f93d08057187c01584e90716096a036c4c50b1d00be262802f0cd601b2057c0ef000d02ae80883811f09018e0b584d1100a069a02acb8317220b74600401982120384330901a801b0ad42074007800e003408781d703ba003408781d500310036000800d0bca0252006c001012a018c0068055057e09aa02ac06300aa131400081230e9622ec40080ab015e07440bf948f0c36018a057c00d04d2099a055c06300aa131400082b30155018e006826b000201542628063056a02aeb41809480c70b8c0ee4055815e0ab402a81d103ba01540ea810f001a06ec0554055833a015403181d70311018e05a82e300c502d60ca80b50572055412581f6816b07d405082a3021e00340008173058a58bc05a80f101fe551c263803681ff07d40508001054602d40b98e61006d03c605081f502e600dc00d84331cc221a205ac1e11e0a507ca11405583ea000402a809701e20a8c17181d7021e02d4352847501fe078437181a9263103fe17181d7000203fc0c082470519048e150809481ff043c0069259119e200c04a826904d503c602a81f501e210ac15d4055824603fc092810f001a1bfc0df812b058e1e1ca9482c1016e45247e2815300a904ae17180ff024a043c00681c505821d6413540ff824a043c00681f5015e000409181bf05c604ac07f80b5801a02bc141822f050e09fc05a82f282571e1c10140ff85460784352867d041a216c07f86dd012a0ab413581c510621ff4a4f412583ae048e00c81dc823b194c9ce411ba2ba131c90b405b952e016c9b983ea823334d442a8c40822b34d4640406186660182089c3330b5101c61a8807082231674038410d86a601c2085c3b900e104262368070820f0d340384105869601c2081c35700e103de22c807081e70d0403840eb867601c2074c35900e103961aa807081c3167c03840dd8b3201c205cc4ed0171036638d80f681ab1394081404d812e0b9201ec04d007902ee27680ba818314cc05740bf987e02ba052c7890c11025e05284790f0a13b428680a504de11e427686db093e1bc421e8059215a02943c286db012e036205ec34900e102d6262819c814b02940fa40ad900a1342031c063021d02ae0a082ef04d5029605280ab0f06043c405806281572644052880b01e1029627686db0f0a144423c8629014a042c28640a78c721b2a052c6db10161e1423c83ed0222) (ReplayFast.packedGroup 6 0xaa421d8437002a059cb10820d04164af4355807d06d5007e00e81e103760974057813902c2059400f8aa10552083409a863704ba02bc003801f15420784154820d0d56082c010802f0066033c28580af0022493a019c0af002240a2017c1e104ba02bc0038713005e00cc23b80dd153900ce0578011203d00be10580af000e030c285801b002201f48b640218e764b642f885d50c76012c3fd8f571c563bec23b810c803f097405787430f4618dc008926b206e1c2438980c324fe497c21b9176803b07840dd825d01da02bc00086ef235224e4060823128b62a84090813702ca026c054801d16023014091801f11764a4c268401f815e00046168aa124224c446148039184d007604d825d015e2a8430a80ed0002001c00e8b4118fe0afc0b580ad0345007615085e5003a225494b87470a16010200ec6150c8e1c24315807a802709740578a22801f000c057800703aa014c0078bbb01c62f0c0ea80af00022dd40e18b8701da0b74576400f815e075402981c3000e000c076800104ba2be45f680e300a9000e0768001000e003c0ea81c30026000c00e825d063e2be402a8b8317220b3427587892a56223a00ec2590025000e009800f03aa000c12c8a330026096400781d5000e007cb279293102a55ac00e8126803f004c12c800f03aa03b44fe401d8a2228d2009c021013e003c0e180af0002004c00e801f0042003c0e18007015e2a8c35e87c915422a5c04f83c914aa035454a401d803e008400781c303aa02bc0008007003a00cc6188c29005e3012019caa309d61e240198c79177257cc039888f0fbe185440185a5028e3422019ca55005f01cc3c495f30fba1eec3ef8803057e112404f84e10792145421386bb00be029471384830c2a4ea409f401d8042027c00e800e803f003c00f81d5015e1d1200fc021013e003c057801d02a200d4551401d838602bc0008013812a018c52a400f801e004c12e956f0041004e07680af003a004c503401d801e097401780af001e007415f8a5503761d1200ec01d015e2a84000800f0dfe0ba4091809f003e2a5495b9310803f003c37f80af05d2007422d8155003d00be000801d015e2a840918737013e1384069800f000e2a8c04a8a9709d655d412f88bb1446200442981bb089e522c52a8a7f0d760afc0b582cd0ef2076c406402181da02bc503401f8832037402f810b0256036c9c680de803b02bc076800f00260074551956f140d00760098007001e1bfc05784eb0efe0ba400e881f045a389c2d286e70dda001c3bf827d0dfe02bc3e4801f08fa023c54a80dd010d007600e8013001e116c0578a970792028c53f82cd0182095c535401d815e004c0768a0680270974007c07502a6001c010848308fe000400780bf0026183c017809f083203b402680b706fe4d4c1898033006e016400e80c91ff2041481340338e3e1c9408b81312865008601980070042004c0a9800f005e03b4057800100ea02fc307809f083200fc0678fbe807f0dfc01f8059098e4e8404180570036506410884131ed1015e1b194bc807f02dc0f0837f017e183c01f80150aa616fca41831901421a9416482112742015c118871b2b4900ce00380210002054c00780bf0026183c019802f013e106407680af00d202dc1bf81e100fe00fc00a85530b7e520c18c80a10d4a0b2410893a100ae08c403a871b24b501fe20c815301da003c017809f017e00cc00980690002183c02c93a100ea073480e4075802600cc0a9800f017e00bc00080ef00ea593c04a9293102a2502034c0010c1e41748ae916b070201d40428ab88043004c20c8153005e027c00780f700420054076806906fe4eec00080bf0c1e0c0455c841902a6003c017809f0066004c07b8021000202fc307806b00fe01d4042c64129f101fe068901c80d7000430781332471008618a801b0afe0cbc8a5915d020e3ef2009c153001e00bc04f841901da0004003802108fe1a9404580f1060a03dc009831b098e59c408d8fbd01d245a2009c30501ee0c2c23f86a5082e02fc20c80b500d202dc0d58013023a15ec2ba4069a2aa45740798fbc807f120c1b54021800e003c265803302a602fc017809f01da0004035848301ce00c41838309007e00542df85b1013200840a08393009e1c84048837707f1008605f809f0c1602140378021242601fc416838b0a060e7c852403f800e000405780ed02a600bc04f800f006601ac05f803106c60c1c0738483099603d40a08393096e0ddc0348f050376502404281fd023e00fa034c41925d2027c2708085230205a490980a125da04f4a9a82b500d103d620c80bf05ae4bb490980848063120c1c892db0036221c01840e782a6001c00080ed005e027c007803300d6120c20c8375001e001c20c80ed06fe4d4c0a98001015e00bc04f803300d6120c0738f05037603ec31b8e0d02f24a4c00888150299039e0078007083203b41bf935302a602dc0f08001005e027c019806b0906508c073801511a62e7a073c277016e0cc4974823080d702fc20c80f5277a01ac1bf935301cd03d61c892db05ae221c1bb8215024a0142035c0f708324ef40358809001200ec45685a7022e45541cf90a080d702fc035915d01ea459a035c0bf00d645a407a917080d703a47de80f51f8900ce0a9800f005e027c20c80ed000e1e1428880b700d6)) (q (ReplayFast.packedGroup 6 0x14003879b0021002e009800709d200140e181d50002002c28684970cbe198400d80151e0a398407c800e8017004c00380050386075431e84a3094a1324284800d0ca6197400d801500563da44528e610016008c01d801d003e00940658027002e05740ab9100802f00a400b88dc804b001432e8653004a40441d19028804b00140ea81c30026197400a8e6100363da417680050026197432981d50052009404d808d07460222014c4651451009600281d50386004c00a8e61064618f40768011022609b444180b30c723edc01e8fc0803f00140ea81c3002600547308f9b0196425c0139095207a426cb049092803b00140ea81c3002600547308045003a436c8238f9321ce42fcb0490ae803b46b400e804311ba1f0c31c803d20de477c8e98e5522fd00761d1900e801b001c2848013001a496a00bd4010225003600384c9002600140e181d501da02bc000800d152e02742328a9f012e16ec00d80151ed2398407c8aed17862dd416e8b86801b001c28484c9002600140768033018e03340678fbf1f5a23fc049805d0b7609b2002c007004a142401c8025000a004c07680af0002001c00b83c70796007400f804f05ea17740148097001a2a840918a07152e01b4551400d807200140768001017a00349458ac8801b025401680fd098a003450c402d812a03f45734029807200cc0578aa1152e131454f846500b5007600080390c1e0014009801d076a010200ec039000a03b405780010052007404b8133006a2afc9608a9480531bfc01b4017807203b40578001005a00a400b8037003b2d646ac82b50039005e00080390c1e02bc01287a3000a004c0768033076a2a8400b8123110248e480990df0c2a032c06283a9127244bc8b092f3243500a601680290021007e00d801f072100a60578039004a1e8c00280130002001c0a580a1017656840148031275a4fd400d403182963c140184029829600a4088403182960c2418380b90b8604ec8c0402d800e00e401280050026000404b803f005a00d40238030806b0ed401a4047800e000401c809700260014012803f005a011c27480af0b9a0e4c4118309060e0ddc212843d08820d8c190832300fa02c40258051051e553c775918102d205e430b8080808f025c274860f05ae4bf4018855907120c2404c860b097220b41918f0e805b001c0008013000a009401c803f09d201bc02385dd0c1e0b5c2e6803100fa15641c4809909723c7401680cb1ce9011e00384e9002600940008005007200fc023871b087a0d8c9d6804180d604cc0204047800e13a400980250002001401c8097007e568c023804b8c62175ca648393026601da01fc03f021601bca2b8059260242b416b80478c7e033c9cf4041819e404a01fc09709d2038421e80d9002900e600380250f2200dc00380250efe1e4400280af153e000405e928b15c900de12f8010806b02bc0008a95012a03f455f403384b20042012c013000e13a47118025099a000430781032062033c92d402580261c040034005815e2a7400080bd01da009404b8013000e13a45098ae12c1e205440b8ec7078e0f2c561809715c24a34a4e929329fa139c069800500ce2b7a017c61f000d009605782e88027004c0038479015e00941744027a25a42641d1913c804b001c23c80218386075407680af0002001c008805304b2097c0718c2f1686320416e8d76803f4b6c2e985428027001c23c80af0c7a004c050814b0021004e00384790c7a001c23b81bb0b92004400384770a1601240874011800603b405780010022004c00f81bb00a623e457c8b8317da0b240f089f1102a1fbc60086ef127206c498b401f8026093c008800f000603b40578001000e04a400f88c314ee08b460b8b2318ca05ac069829913e220549468801293e34048d4877f059a1bbc49c8cff0c2a1cdc30c401f804200440098243000603b4000801f16d62c545838b35235220fc5b9401f8042003c00880130486000c0008027003e0092013cd391ba2316465791a905ba377a012c119194a302c63891a901fa32d2010c00f0022004c07681290002001c00f8021004a31644078cae804b04646058c9701fa1b2465a877f196500865b68b15160e2d640978648803f000400980bd001e004407681290486000c16c8815252622c40108b6d160e2cd407e801f16e5008607680030022003c0098129000202f416c8815252622c412182190292007e00384cb059a1bbc49c820f262d007605e82d9102e4a5c01340138022003c07680af00022f046b88b43022a30ba008c00f01da02bc000825d04ae004c0dd8011163629dc6088d3518c1004600981bb04ba003c00180ed015e00040088b3d1856359469a8c7a8023004c0dd800f0022092c12e80af18ce000460d8d0d01da34d45944011801e004c00f801d059a06ec31b825d037602bc00e82cd0022001c23b827703c211c403c850b206e030c010938d004a47ec866839f240900960758107243900868b18107229d007e0078013003a0b340dd825d01da02bc00f86370022008438580c7019e40d481b80471f81008680f90e9210e030c021802522da0184114822b0f864784053925c803f042431b8011203e48ec074810701e6493c9068431244900760f080af000e007400f9547262e10dc21d80210f462e7c274861f0a1a01f41b5805c8043) (q (ReplayFast.packedGroup 3 0xc076800b000e06ec1114007800e000c00280088017001c001800503aa002612c8a2a800f001400180af1531001600384e90026001400486bf004100260048013000e00140e181d501da000400580970f3616ec00d80151e0a3984176809513fa287416e8a348017002c0098007000a01940ea8001001a025451985e9144d00360058013000e001403280af000200cc12f8aa1185e17a46ac4009802600340178071000a002c2ee800d0cc600bc009801b062600248568014801b00140ea81c3000e004c33080151cc2000400d8f050cb21e6c00585dd001a012411c80d7235a00640728fe5015640a40cf8c96801b) (ReplayFast.packedGroup 0 0x1000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34130 : (runProg 6 (evenMask 217) (s34130,get4 s34130 0) p34130).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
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
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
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
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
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
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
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
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h28 h39 h64 h72 h76 h78 h80 h88 h103
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34130 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3536,(R Z6849 u68 68),(R u1 Z3 1)⟩,⟨Z1343,(R (R Z5059 u14 14) u78 78),(R Z7742 u104 104),Z1343⟩,⟨Z2175,Z5416,Z2175,Z2175⟩,⟨Z2777,(R Z5989 u68 68),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z446 65),Z3774,(R (R Z7012 u70 70) u104 104),(R u65 Z446 65)⟩,⟨(R u93 Z1489 93),(R (R Z5128 u14 14) u78 78),(R Z7852 u64 64),(R u93 Z1489 93)⟩,⟨Z2282,Z5539,Z2282,Z2282⟩,⟨Z2959,Z6220,Z2959,Z2959⟩⟩,⟨⟨Z894,(R (R Z4154 u14 14) u78 78),Z7202,Z894⟩,⟨Z1736,Z5211,Z1736,Z1736⟩,⟨(R u80 Z2468 80),Z5651,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3054,(R Z6570 u104 104),Z3054,Z3054⟩⟩,⟨⟨(R Z1117 u24 24),Z4422,Z7495,(R Z1117 u24 24)⟩,⟨Z1940,Z5323,Z1940,Z1940⟩,⟨(R u113 Z2605 113),Z5771,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3294,(R (R Z6722 u68 68) u70 70),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,(R Z6866 u68 68),(R u65 Z34 65)⟩,⟨Z1380,(R (R Z5076 u14 14) u78 78),Z7776,Z1380⟩,⟨Z2203,Z5451,Z2203,Z2203⟩,⟨(R u39 Z2807 39),(R Z6016 u68 68),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u12 Z522 12),Z3845,(R Z7061 u71 71),(R u12 Z522 12)⟩,⟨(R u29 Z1509 29),(R (R Z5146 u14 14) u78 78),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2315 109),Z5570,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2986,Z6280,Z2986,Z2986⟩⟩,⟨⟨Z936,(R (R Z4182 u14 14) u78 78),Z7252,Z936⟩,⟨Z1799,Z5243,Z1799,Z1799⟩,⟨(R u113 Z2508 113),Z5674,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3089,(R Z6606 u104 104),Z3089,Z3089⟩⟩,⟨⟨(R Z1169 u24 24),Z4527,(R Z7540 u104 104),(R Z1169 u24 24)⟩,⟨(R u39 Z1986 39),Z5349,(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨Z2649,Z5803,Z2649,Z2649⟩,⟨Z3311,(R Z6751 u68 68),Z3311,Z3311⟩⟩⟩,⟨⟨⟨Z88,Z3682,(R (R Z6888 u70 70) u71 71),Z88⟩,⟨(R u28 Z1418 28),(R (R Z5093 u14 14) u78 78),(R Z7804 u104 104),(R u28 Z1418 28)⟩,⟨Z2238,Z5478,Z2238,Z2238⟩,⟨Z2843,(R Z6082 u70 70),Z2843,Z2843⟩⟩,⟨⟨(R u12 Z569 12),Z3876,(R Z7101 u71 71),(R u12 Z569 12)⟩,⟨(R u29 Z1568 29),(R (R Z5173 u14 14) u78 78),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2332 45),Z5595,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3005,Z6388,Z3005,Z3005⟩⟩,⟨⟨Z983,Z4238,Z7288,Z983⟩,⟨Z1825,Z5264,Z1825,Z1825⟩,⟨(R u49 Z2526 49),Z5707,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6644,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u88 Z1236 88),Z4587,(R Z7565 u64 64),(R u88 Z1236 88)⟩,⟨Z2044,Z5370,Z2044,Z2044⟩,⟨Z2675,Z5846,Z2675,Z2675⟩,⟨Z3341,(R Z6775 u68 68),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3735,(R Z6949 u70 70),(R Z164 u8 8)⟩,⟨(R u28 Z1435 28),(R (R Z5111 u14 14) u78 78),Z7830,(R u28 Z1435 28)⟩,⟨(R u12 Z2255 12),Z5510,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u88 Z2884 88),(R Z6154 u71 71),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4132 u14 14) u78 78),(R (R Z7148 u71 71) u104 104),(R Z748 u16 16)⟩,⟨(R u88 Z1647 88),(R (R Z5189 u14 14) u78 78),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u45 Z2395 45),Z5616,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3034,(R Z6448 u64 64),Z3034,Z3034⟩⟩,⟨⟨(R u88 Z1016 88),Z4300,(R Z7372 u104 104),(R u88 Z1016 88)⟩,⟨Z1846,Z5294,Z1846,Z1846⟩,⟨(R u113 Z2558 113),Z5734,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R Z3233 u64 64),Z6680,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u93 Z1281 93),Z4674,Z7614,(R u93 Z1281 93)⟩,⟨Z2150,Z5389,Z2150,Z2150⟩,⟨Z2743,Z5871,Z2743,Z2743⟩,⟨Z3465,(R (R Z6810 u68 68) u104 104),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3575,(R Z6853 u68 68),(R u65 Z19 65)⟩,⟨Z1353,(R (R Z5063 u14 14) u78 78),Z7748,Z1353⟩,⟨Z2179,Z5424,Z2179,Z2179⟩,⟨Z2781,(R Z5994 u68 68),Z2781,Z2781⟩⟩,⟨⟨(R u12 Z475 12),Z3799,(R (R Z7021 u64 64) u70 70),(R u12 Z475 12)⟩,⟨(R u93 Z1493 93),(R (R Z5133 u14 14) u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2292 u76 76),Z5545,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z2969,(R Z6230 u64 64),Z2969,Z2969⟩⟩,⟨⟨Z906,(R (R Z4164 u14 14) u78 78),Z7208,Z906⟩,⟨Z1751,Z5220,Z1751,Z1751⟩,⟨(R u80 Z2477 80),Z5656,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R u28 Z3061 28),Z6580,(R u28 Z3061 28),(R u28 Z3061 28)⟩⟩,⟨⟨Z1128,Z4448,Z7522,Z1128⟩,⟨Z1956,Z5330,Z1956,Z1956⟩,⟨(R u113 Z2615 113),Z5777,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3298,(R (R Z6734 u68 68) u71 71),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3639,(R Z6870 u68 68),(R u1 Z38 1)⟩,⟨Z1403,(R (R Z5081 u14 14) u78 78),Z7783,Z1403⟩,⟨Z2212,Z5457,Z2212,Z2212⟩,⟨Z2820,(R Z6024 u68 68),Z2820,Z2820⟩⟩,⟨⟨Z554,Z3850,(R Z7085 u71 71),Z554⟩,⟨(R u93 Z1533 93),(R (R Z5152 u14 14) u78 78),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2319 109),Z5577,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2990,(R Z6292 u64 64),Z2990,Z2990⟩⟩,⟨⟨Z957,(R (R Z4187 u14 14) u78 78),(R Z7264 u64 64),Z957⟩,⟨(R Z1812 u103 103),Z5247,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2512 113),Z5690,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3099,(R Z6614 u104 104),Z3099,Z3099⟩⟩,⟨⟨(R Z1173 u24 24),Z4538,(R Z7544 u104 104),(R Z1173 u24 24)⟩,⟨(R u39 Z1996 39),Z5353,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2653,Z5811,Z2653,Z2653⟩,⟨Z3315,(R Z6757 u68 68),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3691,(R (R Z6895 u70 70) u71 71),(R u1 Z92 1)⟩,⟨(R u28 Z1422 28),(R (R Z5098 u14 14) u78 78),(R (R Z7811 u64 64) u104 104),(R u28 Z1422 28)⟩,⟨Z2242,Z5489,Z2242,Z2242⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z6100 u64 64) u70 70),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z3881,(R Z7128 u71 71),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u93 Z1590 93),(R (R Z5177 u14 14) u78 78),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2356 109),Z5602,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3012,(R Z6400 u64 64),Z3012,Z3012⟩⟩,⟨⟨Z988,Z4250,(R Z7331 u64 64),Z988⟩,⟨Z1829,Z5272,Z1829,Z1829⟩,⟨(R u49 Z2530 49),Z5712,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3181 u64 64),(R Z6652 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u88 Z1240 88),Z4608,(R Z7597 u104 104),(R u88 Z1240 88)⟩,⟨(R u45 Z2084 45),Z5376,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2679,Z5851,Z2679,Z2679⟩,⟨Z3357,(R Z6796 u68 68),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u14 14),Z3741,(R Z6955 u70 70),(R (R Z269 u8 8) u14 14)⟩,⟨(R u29 Z1472 29),(R (R Z5115 u14 14) u78 78),(R Z7836 u64 64),(R u29 Z1472 29)⟩,⟨(R u12 Z2260 12),Z5522,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u49 Z2901 49),(R (R Z6166 u64 64) u71 71),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R Z776 u71 71),(R (R Z4138 u14 14) u78 78),(R Z7154 u71 71),(R Z776 u71 71)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5194,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2409 109),Z5634,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3041,(R Z6540 u104 104),Z3041,Z3041⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z4310,Z7377,(R (R Z1039 u68 68) u92 92)⟩,⟨(R Z1865 u104 104),Z5298,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u49 Z2577 49),Z5742,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3242,Z6684,Z3242,Z3242⟩⟩,⟨⟨(R u93 Z1293 93),Z4691,Z7618,(R u93 Z1293 93)⟩,⟨Z2156,Z5403,Z2156,Z2156⟩,⟨Z2754,(R (R Z5954 u68 68) u70 70),Z2754,Z2754⟩,⟨Z3491,(R Z6814 u68 68),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3593,(R (R Z6857 u68 68) u104 104),(R u65 Z24 65)⟩,⟨(R Z1357 u92 92),(R (R Z5068 u14 14) u78 78),Z7760,(R Z1357 u92 92)⟩,⟨Z2184,Z5432,Z2184,Z2184⟩,⟨Z2785,(R Z6001 u68 68),Z2785,Z2785⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z3823,(R (R Z7033 u64 64) u70 70),(R (R Z507 u76 76) u78 78)⟩,⟨(R u93 Z1498 93),(R (R Z5137 u14 14) u78 78),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2298 45),Z5550,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2975,Z6244,Z2975,Z2975⟩⟩,⟨⟨Z922,(R (R Z4171 u14 14) u78 78),Z7217,Z922⟩,⟨Z1759,Z5226,Z1759,Z1759⟩,⟨(R u49 Z2492 49),Z5663,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u28 Z3068 28),Z6588,(R u28 Z3068 28),(R u28 Z3068 28)⟩⟩,⟨⟨Z1139,Z4468,Z7528,Z1139⟩,⟨(R (R Z1973 u70 70) u104 104),Z5337,(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨Z2628,Z5783,Z2628,Z2628⟩,⟨Z3302,(R (R (R Z6740 u68 68) u71 71) u104 104),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3647,(R (R Z6877 u64 64) u68 68),(R u1 Z42 1)⟩,⟨(R Z1408 u92 92),(R (R Z5085 u14 14) u78 78),(R Z7790 u64 64),(R Z1408 u92 92)⟩,⟨Z2221,Z5463,Z2221,Z2221⟩,⟨(R Z2834 u103 103),(R Z6046 u70 70),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z558,Z3856,(R Z7089 u71 71),Z558⟩,⟨(R u29 Z1554 29),(R (R Z5156 u14 14) u78 78),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2323 109),Z5583,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2994,Z6366,Z2994,Z2994⟩⟩,⟨⟨Z962,Z4198,(R Z7270 u104 104),Z962⟩,⟨(R Z1817 u103 103),Z5253,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2516 113),Z5697,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3103 u92 92),(R (R Z6625 u64 64) u104 104),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨(R u88 Z1181 88),Z4555,Z7549,(R u88 Z1181 88)⟩,⟨(R u39 Z2031 39),Z5359,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2662,Z5816,Z2662,Z2662⟩,⟨Z3320,(R Z6761 u68 68),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3710,(R Z6903 u70 70),(R u1 Z102 1)⟩,⟨(R u28 Z1426 28),(R (R Z5102 u14 14) u78 78),Z7820,(R u28 Z1426 28)⟩,⟨(R u12 Z2246 12),Z5496,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2868,(R Z6134 u71 71),Z2868,Z2868⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z3885,(R Z7138 u71 71),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1594 93),(R (R Z5181 u14 14) u78 78),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2361 109),Z5607,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3023,Z6424,Z3023,Z3023⟩⟩,⟨⟨Z993,Z4270,(R Z7361 u64 64),Z993⟩,⟨Z1833,Z5276,Z1833,Z1833⟩,⟨(R u113 Z2550 113),Z5716,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3202,Z6660,Z3202,Z3202⟩⟩,⟨⟨(R u88 (R u72 Z1244 72) 88),Z4618,Z7603,(R u88 (R u72 Z1244 72) 88)⟩,⟨(R u109 Z2121 109),Z5380,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2708 113),Z5857,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3384,(R Z6800 u68 68),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u39 Z319 39),Z3760,(R Z6994 u70 70),(R u39 Z319 39)⟩,⟨(R u29 Z1476 29),(R (R Z5120 u14 14) u78 78),(R Z7842 u64 64),(R u29 Z1476 29)⟩,⟨Z2269,Z5529,Z2269,Z2269⟩,⟨(R u113 Z2928 113),Z6184,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R (R Z4143 u14 14) u78 78),(R (R Z7162 u64 64) u71 71),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5199,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2424 109),Z5639,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3045,Z6550,Z3045,Z3045⟩⟩,⟨⟨(R u93 Z1070 93),Z4356,(R Z7387 u64 64),(R u93 Z1070 93)⟩,⟨(R (R Z1869 u68 68) u104 104),Z5310,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u49 Z2587 49),Z5747,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3258,(R Z6698 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u28 Z1311 28),Z4716,(R Z7626 u64 64),(R u28 Z1311 28)⟩,⟨Z2160,Z5408,Z2160,Z2160⟩,⟨Z2768,(R Z5962 u68 68),Z2768,Z2768⟩,⟨Z3498,(R Z6839 u68 68),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3617,(R (R (R Z6862 u64 64) u68 68) u104 104),(R u65 Z28 65)⟩,⟨(R u28 Z1368 28),(R (R Z5072 u14 14) u78 78),(R Z7770 u104 104),(R u28 Z1368 28)⟩,⟨Z2189,Z5441,Z2189,Z2189⟩,⟨Z2796,(R Z6008 u68 68),Z2796,Z2796⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z3830,(R Z7047 u71 71),(R (R Z511 u76 76) u78 78)⟩,⟨(R u29 Z1502 29),(R (R Z5142 u14 14) u78 78),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2305 45),Z5557,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2982,Z6268,Z2982,Z2982⟩⟩,⟨⟨Z931,(R (R Z4176 u14 14) u78 78),Z7225,Z931⟩,⟨Z1763,Z5234,Z1763,Z1763⟩,⟨(R u49 Z2502 49),Z5668,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3081,(R Z6599 u64 64),Z3081,Z3081⟩⟩,⟨⟨Z1161,Z4504,Z7535,Z1161⟩,⟨(R u39 Z1978 39),Z5342,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2645,Z5788,Z2645,Z2645⟩,⟨Z3306,(R (R Z6745 u68 68) u71 71),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3672,(R Z6881 u68 68),(R u65 Z69 65)⟩,⟨Z1412,(R (R Z5089 u14 14) u78 78),(R Z7798 u104 104),Z1412⟩,⟨Z2231,Z5468,Z2231,Z2231⟩,⟨(R Z2838 u103 103),(R (R Z6072 u70 70) u104 104),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R Z562 u76 76),Z3868,(R Z7097 u71 71),(R Z562 u76 76)⟩,⟨(R u29 Z1564 29),(R (R Z5161 u14 14) u78 78),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2328 109),Z5587,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z2998,Z6376,Z2998,Z2998⟩⟩,⟨⟨Z971,Z4220,(R Z7277 u64 64),Z971⟩,⟨Z1821,Z5257,Z1821,Z1821⟩,⟨Z2522,Z5702,Z2522,Z2522⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6632,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),Z4567,(R Z7556 u64 64),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R u39 Z2036 39),Z5366,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨Z2669,Z5841,Z2669,Z2669⟩,⟨Z3331,(R Z6770 u68 68),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3722,(R (R Z6909 u70 70) u104 104),(R u65 Z129 65)⟩,⟨(R u28 (R u12 Z1430 12) 28),(R (R Z5106 u14 14) u78 78),Z7825,(R u28 (R u12 Z1430 12) 28)⟩,⟨(R u12 Z2251 12),Z5503,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u88 Z2875 88),(R Z6144 u71 71),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4127 u14 14) u78 78),(R (R Z7144 u64 64) u71 71),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5185 u14 14) u78 78),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2385 45),Z5612,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3030,Z6432,Z3030,Z3030⟩⟩,⟨⟨(R u28 Z1003 28),Z4280,Z7366,(R u28 Z1003 28)⟩,⟨Z1837,Z5282,Z1837,Z1837⟩,⟨(R u113 Z2554 113),Z5722,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3208,(R Z6672 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u88 Z1249 88),Z4659,(R Z7608 u104 104),(R u88 Z1249 88)⟩,⟨Z2138,Z5385,Z2138,Z2138⟩,⟨(R u113 Z2720 113),Z5864,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3460,(R Z6804 u68 68),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z421 1),Z3764,(R Z7005 u70 70),(R u1 Z421 1)⟩,⟨(R u93 Z1485 93),(R (R Z5124 u14 14) u78 78),(R Z7847 u64 64),(R u93 Z1485 93)⟩,⟨Z2274,Z5535,Z2274,Z2274⟩,⟨Z2942,Z6208,Z2942,Z2942⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4147 u14 14) u78 78),Z7178,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1727,Z5205,Z1727,Z1727⟩,⟨(R (R Z2458 u16 16) u64 64),Z5644,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3049,(R Z6565 u64 64),Z3049,Z3049⟩⟩,⟨⟨(R u93 Z1083 93),Z4395,Z7491,(R u93 Z1083 93)⟩,⟨(R u109 Z1906 109),Z5318,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2591 49),Z5754,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3263,(R Z6712 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u28 Z1323 28),Z4727,Z7735,(R u28 Z1323 28)⟩,⟨Z2166,Z5412,Z2166,Z2166⟩,⟨Z2772,(R Z5974 u68 68),Z2772,Z2772⟩,⟨Z3505,(R Z6843 u68 68),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3540,(R Z6850 u68 68),(R u1 Z4 1)⟩,⟨Z1350,(R (R Z5060 u14 14) u78 78),(R Z7743 u104 104),Z1350⟩,⟨Z2176,Z5419,Z2176,Z2176⟩,⟨Z2778,(R Z5990 u68 68),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z447 65),Z3793,(R (R (R Z7015 u64 64) u70 70) u104 104),(R u65 Z447 65)⟩,⟨(R u93 Z1490 93),(R (R Z5129 u14 14) u78 78),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2285,Z5541,Z2285,Z2285⟩,⟨Z2965,Z6224,Z2965,Z2965⟩⟩,⟨⟨Z895,(R (R Z4155 u14 14) u78 78),Z7205,Z895⟩,⟨Z1737,Z5212,Z1737,Z1737⟩,⟨(R u80 Z2471 80),Z5652,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3055,(R Z6572 u104 104),Z3055,Z3055⟩⟩,⟨⟨(R Z1119 u24 24),Z4428,Z7496,(R Z1119 u24 24)⟩,⟨Z1943,Z5324,Z1943,Z1943⟩,⟨(R u113 Z2612 113),Z5773,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3295,(R (R (R Z6723 u68 68) u70 70) u104 104),Z3295,Z3295⟩⟩⟩,⟨⟨⟨Z35,Z3633,(R Z6867 u68 68),Z35⟩,⟨Z1386,(R (R Z5077 u14 14) u78 78),Z7777,Z1386⟩,⟨Z2209,Z5452,Z2209,Z2209⟩,⟨Z2815,(R Z6018 u68 68),Z2815,Z2815⟩⟩,⟨⟨Z531,Z3847,(R Z7064 u71 71),Z531⟩,⟨(R u93 Z1527 93),(R (R Z5147 u14 14) u78 78),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2316 109),Z5573,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2987,Z6284,Z2987,Z2987⟩⟩,⟨⟨Z941,(R (R Z4183 u14 14) u78 78),(R Z7256 u64 64),Z941⟩,⟨Z1800,Z5244,Z1800,Z1800⟩,⟨(R u113 Z2509 113),Z5675,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3090,(R Z6608 u104 104),Z3090,Z3090⟩⟩,⟨⟨(R Z1170 u24 24),Z4532,(R Z7541 u104 104),(R Z1170 u24 24)⟩,⟨(R u39 Z1987 39),Z5350,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2650,Z5805,Z2650,Z2650⟩,⟨Z3312,(R Z6754 u68 68),Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3684,(R (R Z6892 u70 70) u71 71),(R u1 Z89 1)⟩,⟨(R u28 (R u12 Z1419 12) 28),(R (R Z5095 u14 14) u78 78),(R Z7805 u104 104),(R u28 (R u12 Z1419 12) 28)⟩,⟨Z2239,Z5479,Z2239,Z2239⟩,⟨Z2846,(R Z6084 u70 70),Z2846,Z2846⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z3877,(R Z7103 u71 71),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u29 Z1569 29),(R (R Z5174 u14 14) u78 78),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2334 45),Z5596,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3006,Z6392,Z3006,Z3006⟩⟩,⟨⟨Z984,Z4239,(R Z7312 u104 104),Z984⟩,⟨Z1826,Z5265,Z1826,Z1826⟩,⟨(R u49 Z2527 49),Z5708,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3158,Z6648,Z3158,Z3158⟩⟩,⟨⟨(R u88 (R u72 Z1237 72) 88),Z4595,Z7588,(R u88 (R u72 Z1237 72) 88)⟩,⟨Z2047,Z5372,Z2047,Z2047⟩,⟨Z2676,Z5847,Z2676,Z2676⟩,⟨Z3351,(R Z6776 u68 68),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3737,(R Z6950 u70 70),(R u1 Z195 1)⟩,⟨(R u29 Z1468 29),(R (R Z5112 u14 14) u78 78),(R Z7831 u64 64),(R u29 Z1468 29)⟩,⟨(R u12 Z2257 12),Z5512,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R Z2887 u104 104),(R Z6156 u71 71),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z750,(R (R Z4134 u14 14) u78 78),(R (R Z7150 u71 71) u104 104),Z750⟩,⟨(R u88 (R u80 Z1652 80) 88),(R (R Z5190 u14 14) u78 78),(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z5618,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3035,Z6534,Z3035,Z3035⟩⟩,⟨⟨Z1019,Z4302,(R Z7373 u104 104),Z1019⟩,⟨Z1847,Z5295,Z1847,Z1847⟩,⟨Z2574,Z5738,Z2574,Z2574⟩,⟨(R Z3234 u64 64),Z6681,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u93 Z1286 93),Z4684,Z7615,(R u93 Z1286 93)⟩,⟨Z2151,Z5399,Z2151,Z2151⟩,⟨Z2748,Z5872,Z2748,Z2748⟩,⟨Z3467,(R Z6811 u68 68),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3585,(R Z6854 u68 68),(R u65 Z21 65)⟩,⟨(R Z1354 u92 92),(R (R Z5064 u14 14) u78 78),Z7749,(R Z1354 u92 92)⟩,⟨Z2180,Z5428,Z2180,Z2180⟩,⟨Z2782,(R Z5996 u68 68),Z2782,Z2782⟩⟩,⟨⟨Z495,Z3800,(R Z7023 u70 70),Z495⟩,⟨(R u93 Z1494 93),(R (R Z5134 u14 14) u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2293 u76 76),Z5546,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2970,(R Z6231 u64 64),Z2970,Z2970⟩⟩,⟨⟨Z907,(R (R Z4166 u14 14) u78 78),Z7210,Z907⟩,⟨Z1755,Z5223,Z1755,Z1755⟩,⟨(R u80 Z2480 80),Z5658,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨(R u28 Z3062 28),Z6582,(R u28 Z3062 28),(R u28 Z3062 28)⟩⟩,⟨⟨(R u88 Z1132 88),Z4454,(R Z7523 u104 104),(R u88 Z1132 88)⟩,⟨Z1967,Z5334,Z1967,Z1967⟩,⟨(R u113 Z2616 113),Z5778,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3299,(R (R Z6735 u68 68) u71 71),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,(R Z6871 u68 68),(R u1 Z39 1)⟩,⟨Z1405,(R (R Z5082 u14 14) u78 78),Z7784,Z1405⟩,⟨Z2215,Z5458,Z2215,Z2215⟩,⟨Z2822,(R (R Z6026 u64 64) u68 68),Z2822,Z2822⟩⟩,⟨⟨Z555,Z3852,(R Z7086 u71 71),Z555⟩,⟨(R u93 Z1535 93),(R (R Z5153 u14 14) u78 78),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2320 109),Z5579,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2991,Z6350,Z2991,Z2991⟩⟩,⟨⟨Z958,(R (R Z4188 u14 14) u78 78),(R Z7265 u104 104),Z958⟩,⟨(R Z1813 u103 103),Z5248,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2513 113),Z5691,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3100 u92 92),(R Z6616 u104 104),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R u88 Z1175 88),Z4540,(R (R Z7545 u64 64) u104 104),(R u88 Z1175 88)⟩,⟨(R u39 Z1998 39),Z5354,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2654,Z5812,Z2654,Z2654⟩,⟨Z3316,(R Z6758 u68 68),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3694,(R (R Z6897 u70 70) u71 71),(R u1 Z99 1)⟩,⟨(R u28 (R u12 Z1423 12) 28),(R (R Z5099 u14 14) u78 78),(R (R Z7814 u64 64) u104 104),(R u28 (R u12 Z1423 12) 28)⟩,⟨Z2243,Z5490,Z2243,Z2243⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6116 u71 71),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u12 Z580 12),Z3882,(R (R Z7129 u71 71) u104 104),(R u12 Z580 12)⟩,⟨(R u93 Z1591 93),(R (R Z5178 u14 14) u78 78),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2357 109),Z5604,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3015,Z6412,Z3015,Z3015⟩⟩,⟨⟨Z989,Z4251,Z7355,Z989⟩,⟨Z1830,Z5273,Z1830,Z1830⟩,⟨(R u49 Z2531 49),Z5713,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3182 u64 64),Z6654,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u88 (R u72 Z1241 72) 88),Z4611,Z7599,(R u88 (R u72 Z1241 72) 88)⟩,⟨(R u109 Z2110 109),Z5377,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2680,Z5852,Z2680,Z2680⟩,⟨Z3359,(R Z6797 u68 68),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z270 u8 8),Z3756,(R Z6961 u70 70),(R Z270 u8 8)⟩,⟨(R u29 Z1473 29),(R (R Z5116 u14 14) u78 78),(R Z7839 u64 64),(R u29 Z1473 29)⟩,⟨(R u12 Z2261 12),Z5523,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u49 Z2902 49),(R (R Z6168 u64 64) u71 71),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z4139 u14 14) u78 78),(R (R Z7157 u64 64) u71 71),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5196,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2411 109),Z5635,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3042,Z6542,Z3042,Z3042⟩⟩,⟨⟨(R u29 Z1044 29),Z4328,Z7378,(R u29 Z1044 29)⟩,⟨(R (R Z1866 u68 68) u104 104),Z5300,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u49 Z2578 49),Z5743,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3244,(R Z6688 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R u93 Z1299 93),Z4706,Z7619,(R u93 Z1299 93)⟩,⟨Z2157,Z5404,Z2157,Z2157⟩,⟨Z2757,(R (R Z5956 u68 68) u70 70),Z2757,Z2757⟩,⟨Z3493,(R Z6815 u68 68),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R (R Z6858 u68 68) u104 104),(R u65 Z25 65)⟩,⟨Z1358,(R (R Z5069 u14 14) u78 78),Z7761,Z1358⟩,⟨Z2185,Z5433,Z2185,Z2185⟩,⟨Z2786,(R Z6002 u68 68),Z2786,Z2786⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z3826,(R Z7039 u71 71),(R (R Z508 u76 76) u78 78)⟩,⟨(R u93 Z1499 93),(R (R Z5138 u14 14) u78 78),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2299 45),Z5552,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2976,Z6256,Z2976,Z2976⟩⟩,⟨⟨Z924,(R (R Z4172 u14 14) u78 78),Z7218,Z924⟩,⟨Z1760,Z5231,Z1760,Z1760⟩,⟨(R u49 Z2493 49),Z5665,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u28 Z3072 28),Z6592,(R u28 Z3072 28),(R u28 Z3072 28)⟩⟩,⟨⟨(R Z1146 u70 70),Z4472,(R Z7530 u64 64),(R Z1146 u70 70)⟩,⟨(R (R Z1974 u70 70) u104 104),Z5339,(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨Z2640,Z5784,Z2640,Z2640⟩,⟨Z3303,(R (R Z6741 u68 68) u71 71),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3649,(R Z6878 u68 68),(R u1 Z43 1)⟩,⟨(R Z1409 u92 92),(R (R Z5086 u14 14) u78 78),(R Z7793 u64 64),(R Z1409 u92 92)⟩,⟨Z2223,Z5464,Z2223,Z2223⟩,⟨Z2835,(R Z6048 u70 70),Z2835,Z2835⟩⟩,⟨⟨(R Z559 u76 76),Z3857,(R Z7091 u71 71),(R Z559 u76 76)⟩,⟨(R u29 Z1555 29),(R (R Z5158 u14 14) u78 78),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2324 109),Z5584,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2995,Z6368,Z2995,Z2995⟩⟩,⟨⟨Z967,Z4199,(R (R Z7271 u64 64) u104 104),Z967⟩,⟨Z1818,Z5254,Z1818,Z1818⟩,⟨(R u113 Z2517 113),Z5699,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3104 u92 92),(R (R Z6626 u64 64) u104 104),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨(R u88 Z1183 88),Z4556,(R Z7551 u64 64),(R u88 Z1183 88)⟩,⟨(R u39 Z2032 39),Z5360,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2663,Z5838,Z2663,Z2663⟩,⟨Z3325,(R Z6762 u68 68),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3716,(R Z6904 u70 70),(R u1 Z103 1)⟩,⟨(R u28 (R u12 Z1427 12) 28),(R (R Z5103 u14 14) u78 78),Z7821,(R u28 (R u12 Z1427 12) 28)⟩,⟨Z2247,Z5497,Z2247,Z2247⟩,⟨(R u88 Z2870 88),(R Z6136 u71 71),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4123 u14 14) u78 78),(R Z7139 u71 71),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1595 93),(R (R Z5182 u14 14) u78 78),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2363 109),Z5608,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3026,Z6426,Z3026,Z3026⟩⟩,⟨⟨(R u28 Z997 28),Z4276,(R Z7362 u104 104),(R u28 Z997 28)⟩,⟨Z1834,Z5278,Z1834,Z1834⟩,⟨(R u113 Z2551 113),Z5719,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3205,Z6664,Z3205,Z3205⟩⟩,⟨⟨(R u88 Z1245 88),Z4620,(R Z7605 u104 104),(R u88 Z1245 88)⟩,⟨(R u109 Z2128 109),Z5381,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2713 113),Z5858,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3385,(R Z6801 u68 68),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u39 Z320 39),Z3761,(R Z6995 u70 70),(R u39 Z320 39)⟩,⟨(R u29 Z1477 29),(R (R Z5121 u14 14) u78 78),Z7844,(R u29 Z1477 29)⟩,⟨Z2270,Z5530,Z2270,Z2270⟩,⟨(R u113 Z2933 113),Z6200,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4144 u14 14) u78 78),(R Z7165 u71 71),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5202,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2435,Z5640,Z2435,Z2435⟩,⟨Z3046,Z6552,Z3046,Z3046⟩⟩,⟨⟨(R u93 Z1076 93),Z4364,Z7390,(R u93 Z1076 93)⟩,⟨(R (R Z1870 u68 68) u104 104),Z5311,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R u49 Z2588 49),Z5748,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3259,(R Z6700 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u28 Z1318 28),Z4718,(R Z7629 u64 64),(R u28 Z1318 28)⟩,⟨Z2162,Z5409,Z2162,Z2162⟩,⟨Z2769,(R Z5964 u68 68),Z2769,Z2769⟩,⟨Z3500,(R (R Z6840 u68 68) u104 104),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3618,(R Z6863 u68 68),(R u65 Z30 65)⟩,⟨(R u28 Z1369 28),(R (R Z5073 u14 14) u78 78),(R Z7771 u104 104),(R u28 Z1369 28)⟩,⟨Z2197,Z5443,Z2197,Z2197⟩,⟨(R u39 Z2797 39),(R Z6010 u68 68),(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨Z512,Z3832,(R Z7049 u71 71),Z512⟩,⟨(R u29 Z1504 29),(R (R Z5143 u14 14) u78 78),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2312 45),Z5558,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2983,Z6272,Z2983,Z2983⟩⟩,⟨⟨Z932,(R (R Z4178 u14 14) u78 78),Z7248,Z932⟩,⟨Z1765,Z5236,Z1765,Z1765⟩,⟨(R u49 Z2505 49),Z5669,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3083,(R Z6600 u64 64),Z3083,Z3083⟩⟩,⟨⟨Z1165,Z4516,Z7536,Z1165⟩,⟨(R u39 Z1982 39),Z5343,(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨Z2646,Z5796,Z2646,Z2646⟩,⟨Z3307,(R (R (R Z6747 u64 64) u68 68) u71 71),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3675,(R (R Z6882 u64 64) u68 68),(R u65 Z70 65)⟩,⟨(R u28 Z1414 28),(R (R Z5090 u14 14) u78 78),(R Z7799 u104 104),(R u28 Z1414 28)⟩,⟨Z2235,Z5471,Z2235,Z2235⟩,⟨(R Z2839 u103 103),(R Z6074 u70 70),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z563 u76 76),Z3873,(R Z7098 u71 71),(R Z563 u76 76)⟩,⟨(R u29 Z1565 29),(R (R Z5162 u14 14) u78 78),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2329,Z5588,Z2329,Z2329⟩,⟨Z2999,Z6378,Z2999,Z2999⟩⟩,⟨⟨Z979,Z4227,Z7278,Z979⟩,⟨Z1822,Z5258,Z1822,Z1822⟩,⟨(R u49 Z2523 49),Z5704,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6634,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),Z4575,Z7559,(R u88 (R u72 Z1233 72) 88)⟩,⟨(R u39 Z2038 39),Z5367,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2671,Z5842,Z2671,Z2671⟩,⟨Z3333,(R (R Z6771 u68 68) u104 104),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3724,(R (R Z6916 u64 64) u70 70),(R u65 Z130 65)⟩,⟨(R u28 Z1431 28),(R (R Z5108 u14 14) u78 78),(R Z7826 u64 64),(R u28 Z1431 28)⟩,⟨(R u12 Z2252 12),Z5505,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z2877,(R Z6146 u71 71),Z2877,Z2877⟩⟩,⟨⟨Z724,(R (R Z4128 u14 14) u78 78),(R (R Z7145 u71 71) u104 104),Z724⟩,⟨(R u88 (R u80 Z1640 80) 88),(R (R Z5186 u14 14) u78 78),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u45 Z2386 45),Z5613,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3031,Z6436,Z3031,Z3031⟩⟩,⟨⟨(R u28 Z1004 28),Z4288,(R Z7369 u64 64),(R u28 Z1004 28)⟩,⟨Z1838,Z5283,Z1838,Z1838⟩,⟨(R u113 Z2555 113),Z5723,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3209,Z6674,Z3209,Z3209⟩⟩,⟨⟨Z1254,Z4664,(R Z7609 u104 104),Z1254⟩,⟨Z2144,Z5386,Z2144,Z2144⟩,⟨Z2731,Z5865,Z2731,Z2731⟩,⟨Z3462,(R (R Z6805 u64 64) u68 68),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z429,Z3765,(R Z7006 u70 70),Z429⟩,⟨(R u93 Z1486 93),(R (R Z5125 u14 14) u78 78),(R Z7848 u64 64),(R u93 Z1486 93)⟩,⟨Z2276,Z5536,Z2276,Z2276⟩,⟨Z2946,Z6212,Z2946,Z2946⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4148 u14 14) u78 78),(R Z7180 u104 104),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1730,Z5206,Z1730,Z1730⟩,⟨(R (R Z2459 u16 16) u64 64),Z5648,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3050,(R Z6566 u64 64),Z3050,Z3050⟩⟩,⟨⟨Z1091,Z4406,Z7492,Z1091⟩,⟨Z1924,Z5320,Z1924,Z1924⟩,⟨(R u113 Z2602 113),Z5757,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3291,(R (R (R Z6713 u68 68) u70 70) u71 71),Z3291,Z3291⟩⟩,⟨⟨Z1327,Z4730,Z7737,Z1327⟩,⟨Z2170,Z5413,Z2170,Z2170⟩,⟨Z2774,(R Z5976 u68 68),Z2774,Z2774⟩,⟨Z3506,(R Z6845 u68 68),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3542,(R Z6851 u68 68),(R u1 Z8 1)⟩,⟨Z1351,(R (R Z5061 u14 14) u78 78),(R Z7744 u104 104),Z1351⟩,⟨Z2177,Z5420,Z2177,Z2177⟩,⟨Z2779,(R Z5992 u68 68),Z2779,Z2779⟩⟩,⟨⟨Z455,Z3794,(R Z7017 u70 70),Z455⟩,⟨(R u93 Z1491 93),(R (R Z5131 u14 14) u78 78),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2290 u76 76),Z5542,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z2967,Z6228,Z2967,Z2967⟩⟩,⟨⟨Z904,(R (R Z4156 u14 14) u78 78),Z7206,Z904⟩,⟨Z1749,Z5213,Z1749,Z1749⟩,⟨Z2473,Z5653,Z2473,Z2473⟩,⟨(R u28 Z3056 28),Z6574,(R u28 Z3056 28),(R u28 Z3056 28)⟩⟩,⟨⟨(R u88 Z1122 88),Z4432,Z7497,(R u88 Z1122 88)⟩,⟨Z1945,Z5328,Z1945,Z1945⟩,⟨(R u113 Z2613 113),Z5775,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3296,(R (R Z6725 u68 68) u70 70),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3635,(R (R Z6868 u64 64) u68 68),(R u1 Z36 1)⟩,⟨Z1400,(R (R Z5078 u14 14) u78 78),Z7778,Z1400⟩,⟨Z2210,Z5454,Z2210,Z2210⟩,⟨Z2817,(R Z6020 u68 68),Z2817,Z2817⟩⟩,⟨⟨Z550,Z3848,(R (R Z7067 u64 64) u71 71),Z550⟩,⟨(R u93 Z1530 93),(R (R Z5150 u14 14) u78 78),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2317 109),Z5574,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2988,Z6288,Z2988,Z2988⟩⟩,⟨⟨Z942,(R (R Z4184 u14 14) u78 78),(R Z7257 u104 104),Z942⟩,⟨Z1801,Z5245,Z1801,Z1801⟩,⟨(R u113 Z2510 113),Z5676,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3092,(R Z6610 u104 104),Z3092,Z3092⟩⟩,⟨⟨(R Z1171 u24 24),Z4533,(R Z7542 u104 104),(R Z1171 u24 24)⟩,⟨(R u39 Z1990 39),Z5351,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2651,Z5807,Z2651,Z2651⟩,⟨Z3313,(R Z6755 u68 68),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3688,(R (R (R Z6893 u70 70) u71 71) u104 104),(R u1 Z90 1)⟩,⟨(R u28 Z1420 28),(R (R Z5096 u14 14) u78 78),(R (R Z7807 u64 64) u104 104),(R u28 Z1420 28)⟩,⟨Z2240,Z5480,Z2240,Z2240⟩,⟨Z2852,(R Z6088 u70 70),Z2852,Z2852⟩⟩,⟨⟨(R u12 Z574 12),Z3878,(R Z7104 u71 71),(R u12 Z574 12)⟩,⟨(R u93 Z1580 93),(R (R Z5175 u14 14) u78 78),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2335 45),Z5598,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3009,Z6396,Z3009,Z3009⟩⟩,⟨⟨Z985,Z4240,Z7317,Z985⟩,⟨Z1827,Z5268,Z1827,Z1827⟩,⟨(R u49 Z2528 49),Z5710,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3179 u64 64),(R Z6650 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u88 Z1238 88),Z4599,Z7590,(R u88 Z1238 88)⟩,⟨(R Z2056 u8 8),Z5373,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2677,Z5848,Z2677,Z2677⟩,⟨Z3352,(R (R Z6778 u64 64) u68 68),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3738,(R (R Z6951 u70 70) u104 104),(R u1 Z200 1)⟩,⟨(R u29 Z1470 29),(R (R Z5113 u14 14) u78 78),(R Z7832 u64 64),(R u29 Z1470 29)⟩,⟨(R u12 Z2258 12),Z5518,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z2893,(R Z6160 u71 71),Z2893,Z2893⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4135 u14 14) u78 78),(R (R (R Z7151 u64 64) u71 71) u104 104),(R u80 Z756 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5191 u14 14) u78 78),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z5621,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3037,Z6536,Z3037,Z3037⟩⟩,⟨⟨(R u88 Z1022 88),Z4304,(R Z7374 u104 104),(R u88 Z1022 88)⟩,⟨Z1852,Z5296,Z1852,Z1852⟩,⟨Z2575,Z5739,Z2575,Z2575⟩,⟨(R Z3235 u64 64),Z6682,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u93 Z1287 93),Z4687,Z7616,(R u93 Z1287 93)⟩,⟨Z2152,Z5400,Z2152,Z2152⟩,⟨Z2749,Z5942,Z2749,Z2749⟩,⟨Z3488,(R Z6812 u68 68),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,(R (R Z6855 u64 64) u68 68),(R u65 Z22 65)⟩,⟨(R Z1355 u92 92),(R (R Z5066 u14 14) u78 78),Z7750,(R Z1355 u92 92)⟩,⟨Z2182,Z5430,Z2182,Z2182⟩,⟨Z2783,(R (R Z5998 u68 68) u104 104),Z2783,Z2783⟩⟩,⟨⟨Z505,Z3811,(R Z7029 u70 70),Z505⟩,⟨(R u93 Z1495 93),(R (R Z5135 u14 14) u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2294 u76 76),Z5547,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z2972,(R Z6232 u64 64),Z2972,Z2972⟩⟩,⟨⟨Z908,(R (R Z4167 u14 14) u78 78),Z7211,Z908⟩,⟨Z1756,Z5224,Z1756,Z1756⟩,⟨(R Z2482 u104 104),Z5659,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3066,Z6584,Z3066,Z3066⟩⟩,⟨⟨(R u88 Z1134 88),Z4458,Z7524,(R u88 Z1134 88)⟩,⟨(R Z1971 u104 104),Z5335,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2617 113),Z5781,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3300,(R (R Z6738 u68 68) u71 71),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3642,(R (R Z6873 u64 64) u68 68),(R u1 Z40 1)⟩,⟨Z1406,(R (R Z5083 u14 14) u78 78),(R Z7786 u64 64),Z1406⟩,⟨Z2218,Z5460,Z2218,Z2218⟩,⟨Z2828,(R (R Z6028 u64 64) u68 68),Z2828,Z2828⟩⟩,⟨⟨Z556,Z3854,(R (R Z7087 u71 71) u104 104),Z556⟩,⟨(R Z1552 u78 78),(R (R Z5154 u14 14) u78 78),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 Z2321 109),Z5580,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2992,Z6352,Z2992,Z2992⟩⟩,⟨⟨Z959,Z4190,(R Z7266 u104 104),Z959⟩,⟨(R Z1814 u103 103),Z5249,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2514 113),Z5692,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3101 u92 92),(R Z6620 u104 104),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨(R u88 Z1178 88),Z4544,Z7546,(R u88 Z1178 88)⟩,⟨(R u39 Z1999 39),Z5357,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2659,Z5813,Z2659,Z2659⟩,⟨Z3318,(R Z6759 u68 68),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3707,(R (R (R Z6900 u64 64) u70 70) u71 71),(R u1 Z100 1)⟩,⟨(R u28 Z1424 28),(R (R Z5100 u14 14) u78 78),(R Z7815 u104 104),(R u28 Z1424 28)⟩,⟨Z2244,Z5491,Z2244,Z2244⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6120 u71 71),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z3883,(R Z7133 u71 71),(R u28 (R u12 Z581 12) 28)⟩,⟨(R u93 Z1592 93),(R (R Z5179 u14 14) u78 78),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2358 109),Z5605,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3018,Z6416,Z3018,Z3018⟩⟩,⟨⟨(R u28 Z991 28),Z4256,Z7357,(R u28 Z991 28)⟩,⟨Z1831,Z5274,Z1831,Z1831⟩,⟨(R u49 Z2532 49),Z5714,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3183,Z6656,Z3183,Z3183⟩⟩,⟨⟨(R u88 Z1242 88),Z4612,Z7601,(R u88 Z1242 88)⟩,⟨(R u109 Z2115 109),Z5378,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2681,Z5854,Z2681,Z2681⟩,⟨Z3373,(R (R Z6798 u68 68) u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u14 14),Z3758,(R Z6962 u70 70),(R (R Z271 u8 8) u14 14)⟩,⟨(R u29 Z1474 29),(R (R Z5117 u14 14) u78 78),Z7840,(R u29 Z1474 29)⟩,⟨(R u12 Z2262 12),Z5526,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u113 Z2921 113),Z6172,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z4140 u14 14) u78 78),(R Z7158 u71 71),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5197,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2420 109),Z5636,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3043,Z6544,Z3043,Z3043⟩⟩,⟨⟨(R u29 Z1056 29),Z4332,Z7379,(R u29 Z1056 29)⟩,⟨(R (R Z1867 u68 68) u104 104),Z5307,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u49 Z2579 49),Z5744,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3245,Z6692,Z3245,Z3245⟩⟩,⟨⟨Z1304,Z4714,(R Z7622 u64 64),Z1304⟩,⟨Z2158,Z5405,Z2158,Z2158⟩,⟨Z2762,(R (R Z5958 u68 68) u71 71),Z2762,Z2762⟩,⟨Z3495,(R Z6816 u68 68),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3614,(R (R Z6859 u68 68) u104 104),(R u65 Z26 65)⟩,⟨(R Z1359 u92 92),(R (R Z5070 u14 14) u78 78),(R Z7762 u64 64),(R Z1359 u92 92)⟩,⟨Z2187,Z5437,Z2187,Z2187⟩,⟨Z2787,(R Z6004 u68 68),Z2787,Z2787⟩⟩,⟨⟨(R Z509 u76 76),Z3827,(R Z7040 u71 71),(R Z509 u76 76)⟩,⟨Z1500,(R (R Z5139 u14 14) u78 78),Z1500,Z1500⟩,⟨(R u45 Z2301 45),Z5555,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2978,Z6260,Z2978,Z2978⟩⟩,⟨⟨Z926,(R (R Z4174 u14 14) u78 78),Z7220,Z926⟩,⟨Z1761,Z5232,Z1761,Z1761⟩,⟨(R u49 Z2497 49),Z5666,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3079,Z6596,Z3079,Z3079⟩⟩,⟨⟨Z1148,Z4502,(R Z7531 u104 104),Z1148⟩,⟨(R Z1975 u70 70),Z5340,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2642,Z5785,Z2642,Z2642⟩,⟨Z3304,(R (R Z6742 u68 68) u71 71),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3651,(R Z6879 u68 68),(R u1 Z44 1)⟩,⟨(R Z1410 u92 92),(R (R Z5087 u14 14) u78 78),(R Z7795 u64 64),(R Z1410 u92 92)⟩,⟨Z2224,Z5466,Z2224,Z2224⟩,⟨(R Z2836 u103 103),(R Z6064 u70 70),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z560 u76 76),Z3861,(R Z7092 u71 71),(R Z560 u76 76)⟩,⟨(R u29 Z1556 29),(R (R Z5159 u14 14) u78 78),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2325 109),Z5585,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2996,(R Z6372 u104 104),Z2996,Z2996⟩⟩,⟨⟨Z969,Z4210,Z7273,Z969⟩,⟨Z1819,Z5255,Z1819,Z1819⟩,⟨(R u113 Z2518 113),Z5700,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3105,(R (R Z6628 u64 64) u104 104),Z3105,Z3105⟩⟩,⟨⟨(R Z1200 u71 71),Z4563,Z7552,(R Z1200 u71 71)⟩,⟨(R u39 Z2033 39),Z5363,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2665,Z5839,Z2665,Z2665⟩,⟨Z3326,(R (R Z6763 u64 64) u68 68),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3718,(R Z6907 u70 70),(R u1 Z104 1)⟩,⟨(R u28 Z1428 28),(R (R Z5104 u14 14) u78 78),(R Z7822 u64 64),(R u28 Z1428 28)⟩,⟨Z2248,Z5499,Z2248,Z2248⟩,⟨Z2871,(R (R Z6138 u71 71) u104 104),Z2871,Z2871⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4124 u14 14) u78 78),(R Z7141 u71 71),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1604,(R (R Z5183 u14 14) u78 78),Z1604,Z1604⟩,⟨(R u45 Z2383 45),Z5610,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3028,Z6428,Z3028,Z3028⟩⟩,⟨⟨(R u28 Z998 28),Z4277,Z7363,(R u28 Z998 28)⟩,⟨Z1835,Z5279,Z1835,Z1835⟩,⟨(R u113 Z2552 113),Z5720,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3206,Z6668,Z3206,Z3206⟩⟩,⟨⟨(R u88 (R u72 Z1246 72) 88),Z4651,(R Z7606 u104 104),(R u88 (R u72 Z1246 72) 88)⟩,⟨Z2133,Z5383,Z2133,Z2133⟩,⟨(R u113 Z2714 113),Z5859,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3405,(R Z6802 u68 68),Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),Z3762,(R (R Z7001 u70 70) u104 104),(R Z321 u8 8)⟩,⟨(R u29 Z1483 29),(R (R Z5122 u14 14) u78 78),(R Z7845 u64 64),(R u29 Z1483 29)⟩,⟨Z2271,Z5531,Z2271,Z2271⟩,⟨(R u113 Z2934 113),(R Z6202 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4145 u14 14) u78 78),(R Z7168 u71 71),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1712,Z5203,Z1712,Z1712⟩,⟨(R Z2456 u64 64),Z5641,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3047,Z6556,Z3047,Z3047⟩⟩,⟨⟨(R u93 Z1077 93),Z4366,(R Z7391 u64 64),(R u93 Z1077 93)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5316,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u49 Z2589 49),Z5749,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3260,Z6704,Z3260,Z3260⟩⟩,⟨⟨(R u28 Z1321 28),Z4719,(R Z7733 u104 104),(R u28 Z1321 28)⟩,⟨Z2164,Z5410,Z2164,Z2164⟩,⟨Z2770,(R Z5966 u68 68),Z2770,Z2770⟩,⟨Z3501,(R Z6841 u68 68),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3619,(R Z6864 u68 68),(R u65 Z31 65)⟩,⟨(R u28 Z1370 28),(R (R Z5074 u14 14) u78 78),(R Z7772 u104 104),(R u28 Z1370 28)⟩,⟨Z2198,Z5444,Z2198,Z2198⟩,⟨Z2802,(R Z6012 u68 68),Z2802,Z2802⟩⟩,⟨⟨(R u12 Z518 12),Z3842,(R Z7059 u71 71),(R u12 Z518 12)⟩,⟨(R u29 Z1505 29),(R (R Z5144 u14 14) u78 78),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2313 109),Z5566,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2984,Z6274,Z2984,Z2984⟩⟩,⟨⟨Z933,(R (R Z4179 u14 14) u78 78),(R Z7249 u104 104),Z933⟩,⟨(R u39 Z1770 39),Z5240,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2506 113),Z5670,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3084,(R Z6602 u104 104),Z3084,Z3084⟩⟩,⟨⟨Z1166,Z4519,(R Z7538 u64 64),Z1166⟩,⟨(R u39 Z1983 39),Z5347,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2647,Z5798,Z2647,Z2647⟩,⟨Z3308,(R Z6748 u68 68),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3677,(R (R Z6884 u70 70) u71 71),(R u65 Z71 65)⟩,⟨(R u28 Z1415 28),(R (R Z5091 u14 14) u78 78),(R (R Z7802 u64 64) u104 104),(R u28 Z1415 28)⟩,⟨Z2236,Z5472,Z2236,Z2236⟩,⟨Z2840,(R Z6076 u70 70),Z2840,Z2840⟩⟩,⟨⟨(R u12 Z567 12),Z3874,(R (R Z7099 u71 71) u104 104),(R u12 Z567 12)⟩,⟨(R u29 Z1566 29),(R (R Z5163 u14 14) u78 78),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2330 45),Z5592,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3000,Z6380,Z3000,Z3000⟩⟩,⟨⟨Z980,Z4232,Z7279,Z980⟩,⟨Z1823,Z5262,Z1823,Z1823⟩,⟨(R u49 Z2524 49),Z5705,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6636,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u88 Z1234 88),Z4576,(R Z7560 u64 64),(R u88 Z1234 88)⟩,⟨Z2041,Z5368,Z2041,Z2041⟩,⟨Z2672,Z5843,Z2672,Z2672⟩,⟨Z3335,(R Z6772 u68 68),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z3729,(R Z6925 u70 70),(R (R Z139 u68 68) u71 71)⟩,⟨(R u28 (R u12 Z1432 12) 28),(R (R Z5109 u14 14) u78 78),Z7828,(R u28 (R u12 Z1432 12) 28)⟩,⟨Z2253,Z5506,Z2253,Z2253⟩,⟨(R u88 Z2879 88),(R Z6148 u71 71),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4130 u14 14) u78 78),(R (R Z7146 u71 71) u104 104),(R Z745 u16 16)⟩,⟨(R u88 Z1641 88),(R (R Z5187 u14 14) u78 78),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z5614,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3032,Z6440,Z3032,Z3032⟩⟩,⟨⟨Z1005,Z4292,(R Z7370 u104 104),Z1005⟩,⟨Z1839,Z5284,Z1839,Z1839⟩,⟨(R u113 Z2556 113),Z5732,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3211,Z6676,Z3211,Z3211⟩⟩,⟨⟨(R u29 Z1255 29),Z4668,(R (R Z7611 u64 64) u104 104),(R u29 Z1255 29)⟩,⟨Z2145,Z5387,Z2145,Z2145⟩,⟨Z2734,Z5869,Z2734,Z2734⟩,⟨Z3463,(R Z6808 u68 68),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z434 65),Z3767,(R (R Z7009 u70 70) u104 104),(R u65 Z434 65)⟩,⟨(R u93 Z1487 93),(R (R Z5126 u14 14) u78 78),(R Z7850 u64 64),(R u93 Z1487 93)⟩,⟨Z2279,Z5537,Z2279,Z2279⟩,⟨Z2952,Z6214,Z2952,Z2952⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4151 u14 14) u78 78),Z7181,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1734,Z5207,Z1734,Z1734⟩,⟨(R (R Z2460 u16 16) u64 64),Z5649,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3051,(R Z6567 u64 64),Z3051,Z3051⟩⟩,⟨⟨Z1095,Z4418,(R Z7493 u104 104),Z1095⟩,⟨Z1936,Z5321,Z1936,Z1936⟩,⟨(R u113 Z2603 113),Z5760,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3292,(R (R Z6714 u68 68) u70 70),Z3292,Z3292⟩⟩,⟨⟨Z1341,(R (R Z5057 u14 14) u78 78),(R Z7740 u64 64),Z1341⟩,⟨Z2171,Z5414,Z2171,Z2171⟩,⟨Z2775,(R Z5978 u68 68),Z2775,Z2775⟩,⟨Z3528,(R (R Z6847 u64 64) u68 68),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3543,(R Z6852 u68 68),(R u1 Z18 1)⟩,⟨Z1352,(R (R Z5062 u14 14) u78 78),(R (R Z7747 u64 64) u104 104),Z1352⟩,⟨Z2178,Z5422,Z2178,Z2178⟩,⟨Z2780,(R Z5993 u68 68),Z2780,Z2780⟩⟩,⟨⟨Z459,Z3797,(R Z7018 u70 70),Z459⟩,⟨(R u93 Z1492 93),(R (R Z5132 u14 14) u78 78),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2291 u76 76),Z5544,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z2968,(R Z6229 u64 64),Z2968,Z2968⟩⟩,⟨⟨Z905,(R (R Z4163 u14 14) u78 78),(R Z7207 u104 104),Z905⟩,⟨Z1750,Z5219,Z1750,Z1750⟩,⟨(R u80 Z2474 80),Z5654,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3060,Z6576,Z3060,Z3060⟩⟩,⟨⟨(R u88 Z1125 88),Z4444,(R Z7500 u64 64),(R u88 Z1125 88)⟩,⟨Z1948,Z5329,Z1948,Z1948⟩,⟨(R u113 Z2614 113),Z5776,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3297,(R (R Z6731 u68 68) u71 71),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3637,(R Z6869 u68 68),(R u1 Z37 1)⟩,⟨Z1402,(R (R Z5079 u14 14) u78 78),(R Z7781 u64 64),Z1402⟩,⟨Z2211,Z5455,Z2211,Z2211⟩,⟨Z2818,(R Z6022 u68 68),Z2818,Z2818⟩⟩,⟨⟨Z551,Z3849,(R Z7082 u71 71),Z551⟩,⟨(R u93 Z1531 93),(R (R Z5151 u14 14) u78 78),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2318 109),Z5576,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2989,(R Z6290 u64 64),Z2989,Z2989⟩⟩,⟨⟨Z943,(R (R Z4186 u14 14) u78 78),Z7260,Z943⟩,⟨Z1811,Z5246,Z1811,Z1811⟩,⟨(R u113 Z2511 113),Z5679,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3095,(R Z6612 u104 104),Z3095,Z3095⟩⟩,⟨⟨(R Z1172 u24 24),Z4534,(R Z7543 u104 104),(R Z1172 u24 24)⟩,⟨(R u39 Z1993 39),Z5352,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2652,Z5809,Z2652,Z2652⟩,⟨Z3314,(R (R Z6756 u68 68) u104 104),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3690,(R (R Z6894 u70 70) u71 71),(R u1 Z91 1)⟩,⟨(R u28 (R u12 Z1421 12) 28),(R (R Z5097 u14 14) u78 78),(R Z7810 u104 104),(R u28 (R u12 Z1421 12) 28)⟩,⟨Z2241,Z5488,Z2241,Z2241⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z6092 u70 70),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),Z3880,(R (R Z7106 u64 64) u71 71),(R u28 (R u12 Z575 12) 28)⟩,⟨(R u93 Z1583 93),(R (R Z5176 u14 14) u78 78),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2337 45),Z5601,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3011,(R Z6398 u64 64),Z3011,Z3011⟩⟩,⟨⟨Z986,Z4247,Z7323,Z986⟩,⟨Z1828,Z5271,Z1828,Z1828⟩,⟨(R u49 Z2529 49),Z5711,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3180 u64 64),(R Z6651 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u88 (R u72 Z1239 72) 88),Z4607,Z7594,(R u88 (R u72 Z1239 72) 88)⟩,⟨Z2083,Z5375,Z2083,Z2083⟩,⟨Z2678,Z5850,Z2678,Z2678⟩,⟨Z3353,(R Z6793 u68 68),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),Z3739,(R Z6954 u70 70),(R (R Z244 u70 70) u71 71)⟩,⟨(R u29 Z1471 29),(R (R Z5114 u14 14) u78 78),Z7835,(R u29 Z1471 29)⟩,⟨Z2259,Z5521,Z2259,Z2259⟩,⟨(R u49 Z2895 49),(R Z6164 u71 71),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4136 u14 14) u78 78),(R Z7152 u71 71),(R u80 Z757 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5192 u14 14) u78 78),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2398 45),Z5624,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3038,(R Z6538 u104 104),Z3038,Z3038⟩⟩,⟨⟨(R u88 Z1028 88),Z4308,(R (R Z7376 u64 64) u104 104),(R u88 Z1028 88)⟩,⟨Z1858,Z5297,Z1858,Z1858⟩,⟨(R u49 Z2576 49),Z5740,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3237,Z6683,Z3237,Z3237⟩⟩,⟨⟨(R u93 Z1292 93),Z4690,(R Z7617 u64 64),(R u93 Z1292 93)⟩,⟨Z2154,Z5401,Z2154,Z2154⟩,⟨Z2750,(R Z5950 u64 64),Z2750,Z2750⟩,⟨Z3489,(R Z6813 u68 68),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,(R (R Z6856 u68 68) u104 104),(R u65 Z23 65)⟩,⟨(R Z1356 u92 92),(R (R Z5067 u14 14) u78 78),(R Z7753 u64 64),(R Z1356 u92 92)⟩,⟨Z2183,Z5431,Z2183,Z2183⟩,⟨Z2784,(R (R Z6000 u68 68) u104 104),Z2784,Z2784⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3813,(R (R Z7030 u64 64) u70 70),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1496 93),(R (R Z5136 u14 14) u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2297 45),Z5549,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2973,Z6240,Z2973,Z2973⟩⟩,⟨⟨Z920,(R (R Z4168 u14 14) u78 78),(R Z7214 u64 64),Z920⟩,⟨Z1757,Z5225,Z1757,Z1757⟩,⟨(R u49 Z2490 49),Z5660,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u28 Z3067 28),Z6586,(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩,⟨⟨(R u88 Z1136 88),Z4460,Z7525,(R u88 Z1136 88)⟩,⟨(R (R Z1972 u70 70) u104 104),Z5336,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z2626,Z5782,Z2626,Z2626⟩,⟨Z3301,(R (R Z6739 u68 68) u71 71),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3644,(R Z6876 u68 68),(R u1 Z41 1)⟩,⟨(R Z1407 u92 92),(R (R Z5084 u14 14) u78 78),Z7789,(R Z1407 u92 92)⟩,⟨Z2219,Z5461,Z2219,Z2219⟩,⟨Z2831,(R Z6036 u70 70),Z2831,Z2831⟩⟩,⟨⟨Z557,Z3855,(R Z7088 u71 71),Z557⟩,⟨Z1553,(R (R Z5155 u14 14) u78 78),Z1553,Z1553⟩,⟨(R u109 Z2322 109),Z5581,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2993,Z6364,Z2993,Z2993⟩⟩,⟨⟨Z960,Z4196,(R Z7267 u104 104),Z960⟩,⟨Z1815,Z5251,Z1815,Z1815⟩,⟨(R u113 Z2515 113),Z5693,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3102 u92 92),(R Z6624 u104 104),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u88 Z1179 88),Z4550,Z7548,(R u88 Z1179 88)⟩,⟨(R u39 Z2001 39),Z5358,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2660,Z5815,Z2660,Z2660⟩,⟨Z3319,(R Z6760 u68 68),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3708,(R Z6901 u70 70),(R u1 Z101 1)⟩,⟨(R u28 (R u12 Z1425 12) 28),(R (R Z5101 u14 14) u78 78),Z7819,(R u28 (R u12 Z1425 12) 28)⟩,⟨Z2245,Z5494,Z2245,Z2245⟩,⟨Z2867,(R Z6132 u71 71),Z2867,Z2867⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z3884,(R (R Z7137 u71 71) u104 104),(R u28 (R u12 Z585 12) 28)⟩,⟨(R u93 Z1593 93),(R (R Z5180 u14 14) u78 78),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2360 109),Z5606,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3021,(R Z6420 u104 104),Z3021,Z3021⟩⟩,⟨⟨Z992,Z4258,Z7358,Z992⟩,⟨Z1832,Z5275,Z1832,Z1832⟩,⟨(R u113 Z2549 113),Z5715,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3195,Z6658,Z3195,Z3195⟩⟩,⟨⟨(R u88 (R u72 Z1243 72) 88),Z4616,Z7602,(R u88 (R u72 Z1243 72) 88)⟩,⟨(R u109 Z2116 109),Z5379,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u49 Z2682 49),Z5855,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3375,(R Z6799 u68 68),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R Z273 u8 8) u14 14),Z3759,(R Z6964 u70 70),(R (R Z273 u8 8) u14 14)⟩,⟨(R u29 Z1475 29),(R (R Z5118 u14 14) u78 78),(R Z7841 u64 64),(R u29 Z1475 29)⟩,⟨Z2263,Z5528,Z2263,Z2263⟩,⟨(R u113 Z2927 113),Z6180,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z4142 u14 14) u78 78),(R Z7159 u71 71),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5198,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2421 109),Z5637,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3044,Z6548,Z3044,Z3044⟩⟩,⟨⟨(R u29 Z1057 29),Z4336,(R Z7382 u64 64),(R u29 Z1057 29)⟩,⟨(R Z1868 u68 68),Z5309,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u49 Z2586 49),Z5745,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3246,Z6696,Z3246,Z3246⟩⟩,⟨⟨Z1307,Z4715,Z7625,Z1307⟩,⟨Z2159,Z5406,Z2159,Z2159⟩,⟨Z2763,(R (R Z5960 u68 68) u71 71),Z2763,Z2763⟩,⟨Z3496,(R (R Z6817 u64 64) u68 68),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3615,(R (R Z6860 u68 68) u104 104),(R u65 Z27 65)⟩,⟨Z1360,(R (R Z5071 u14 14) u78 78),(R Z7769 u104 104),Z1360⟩,⟨Z2188,Z5440,Z2188,Z2188⟩,⟨(R u39 Z2795 39),(R Z6006 u68 68),(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨(R Z510 u78 78),Z3829,(R (R Z7045 u71 71) u104 104),(R Z510 u78 78)⟩,⟨(R u29 Z1501 29),(R (R Z5141 u14 14) u78 78),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2302 45),Z5556,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2979,(R Z6264 u104 104),Z2979,Z2979⟩⟩,⟨⟨Z927,(R (R Z4175 u14 14) u78 78),Z7224,Z927⟩,⟨Z1762,Z5233,Z1762,Z1762⟩,⟨(R u49 Z2500 49),Z5667,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3080,(R Z6598 u64 64),Z3080,Z3080⟩⟩,⟨⟨Z1160,Z4503,Z7533,Z1160⟩,⟨(R (R Z1976 u70 70) u104 104),Z5341,(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨Z2644,Z5787,Z2644,Z2644⟩,⟨Z3305,(R (R Z6744 u68 68) u71 71),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3652,(R (R Z6880 u64 64) u68 68),(R u1 Z45 1)⟩,⟨(R Z1411 u92 92),(R (R Z5088 u14 14) u78 78),(R Z7797 u104 104),(R Z1411 u92 92)⟩,⟨Z2225,Z5467,Z2225,Z2225⟩,⟨(R Z2837 u103 103),(R Z6068 u70 70),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R Z561 u76 76),Z3866,(R (R Z7094 u64 64) u71 71),(R Z561 u76 76)⟩,⟨(R u29 Z1557 29),(R (R Z5160 u14 14) u78 78),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2326 109),Z5586,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2997,Z6374,Z2997,Z2997⟩⟩,⟨⟨Z970,Z4212,Z7274,Z970⟩,⟨Z1820,Z5256,Z1820,Z1820⟩,⟨(R u113 Z2521 113),Z5701,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6630,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u88 Z1228 88),Z4564,Z7553,(R u88 Z1228 88)⟩,⟨(R u39 Z2035 39),Z5364,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2668,Z5840,Z2668,Z2668⟩,⟨Z3328,(R Z6766 u68 68),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3719,(R Z6908 u70 70),(R u65 Z128 65)⟩,⟨(R u28 (R u12 Z1429 12) 28),(R (R Z5105 u14 14) u78 78),Z7823,(R u28 (R u12 Z1429 12) 28)⟩,⟨(R u12 Z2249 12),Z5501,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u88 Z2873 88),(R (R Z6140 u71 71) u104 104),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4126 u14 14) u78 78),(R Z7143 u71 71),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1606,(R (R Z5184 u14 14) u78 78),Z1606,Z1606⟩,⟨(R u45 (R u39 Z2384 39) 45),Z5611,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3029,Z6430,Z3029,Z3029⟩⟩,⟨⟨Z999,Z4278,Z7364,Z999⟩,⟨Z1836,Z5281,Z1836,Z1836⟩,⟨(R u113 Z2553 113),Z5721,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3207,(R Z6670 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u88 (R u72 Z1247 72) 88),Z4652,(R Z7607 u104 104),(R u88 (R u72 Z1247 72) 88)⟩,⟨Z2136,Z5384,Z2136,Z2136⟩,⟨(R u113 Z2719 113),Z5862,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3434,(R Z6803 u68 68),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z408 1),Z3763,(R Z7003 u70 70),(R u1 Z408 1)⟩,⟨(R u93 Z1484 93),(R (R Z5123 u14 14) u78 78),Z7846,(R u93 Z1484 93)⟩,⟨Z2273,Z5532,Z2273,Z2273⟩,⟨(R u113 Z2939 113),(R Z6204 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4146 u14 14) u78 78),(R (R Z7169 u64 64) u71 71),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1723,Z5204,Z1723,Z1723⟩,⟨(R Z2457 u16 16),Z5643,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3048,Z6564,Z3048,Z3048⟩⟩,⟨⟨(R u93 Z1082 93),Z4378,(R Z7394 u64 64),(R u93 Z1082 93)⟩,⟨(R u109 Z1905 109),Z5317,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2590 49),Z5751,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3261,(R Z6708 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u28 Z1322 28),Z4726,Z7734,(R u28 Z1322 28)⟩,⟨Z2165,Z5411,Z2165,Z2165⟩,⟨Z2771,(R Z5968 u68 68),Z2771,Z2771⟩,⟨Z3503,(R Z6842 u68 68),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3620,(R Z6865 u68 68),(R u65 Z32 65)⟩,⟨Z1375,(R (R Z5075 u14 14) u78 78),(R (R Z7775 u64 64) u104 104),Z1375⟩,⟨Z2199,Z5450,Z2199,Z2199⟩,⟨(R u39 Z2803 39),(R Z6014 u68 68),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u12 Z519 12),Z3843,(R (R Z7060 u71 71) u104 104),(R u12 Z519 12)⟩,⟨(R u29 Z1507 29),(R (R Z5145 u14 14) u78 78),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2314 109),Z5568,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2985,Z6276,Z2985,Z2985⟩⟩,⟨⟨Z934,(R (R Z4180 u14 14) u78 78),Z7251,Z934⟩,⟨Z1789,Z5241,Z1789,Z1789⟩,⟨(R u113 Z2507 113),Z5671,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3086,(R Z6604 u104 104),Z3086,Z3086⟩⟩,⟨⟨Z1167,Z4520,(R Z7539 u104 104),Z1167⟩,⟨(R u39 Z1984 39),Z5348,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2648,Z5799,Z2648,Z2648⟩,⟨Z3309,(R Z6750 u68 68),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z3680,(R (R Z6887 u70 70) u71 71),(R (R Z87 u68 68) u70 70)⟩,⟨(R u28 (R u12 Z1416 12) 28),(R (R Z5092 u14 14) u78 78),(R Z7803 u104 104),(R u28 (R u12 Z1416 12) 28)⟩,⟨Z2237,Z5476,Z2237,Z2237⟩,⟨Z2841,(R Z6080 u70 70),Z2841,Z2841⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z3875,(R Z7100 u71 71),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u29 Z1567 29),(R (R Z5164 u14 14) u78 78),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2331 45),Z5594,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3002,Z6382,Z3002,Z3002⟩⟩,⟨⟨Z981,Z4234,Z7285,Z981⟩,⟨Z1824,Z5263,Z1824,Z1824⟩,⟨(R u49 Z2525 49),Z5706,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6640,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u88 (R u72 Z1235 72) 88),Z4586,(R Z7563 u64 64),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z2042,Z5369,Z2042,Z2042⟩,⟨Z2674,Z5845,Z2674,Z2674⟩,⟨Z3339,(R Z6774 u68 68),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3733,(R Z6946 u70 70),(R u12 Z161 12)⟩,⟨(R u28 (R u12 Z1433 12) 28),(R (R Z5110 u14 14) u78 78),(R Z7829 u64 64),(R u28 (R u12 Z1433 12) 28)⟩,⟨Z2254,Z5508,Z2254,Z2254⟩,⟨(R u88 Z2881 88),(R Z6150 u71 71),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4131 u14 14) u78 78),(R (R Z7147 u71 71) u104 104),(R Z747 u16 16)⟩,⟨(R u88 (R u80 Z1646 80) 88),(R (R Z5188 u14 14) u78 78),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u45 Z2394 45),Z5615,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3033,Z6444,Z3033,Z3033⟩⟩,⟨⟨(R u28 Z1009 28),Z4298,(R Z7371 u104 104),(R u28 Z1009 28)⟩,⟨Z1840,Z5293,Z1840,Z1840⟩,⟨(R u113 Z2557 113),Z5733,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R Z3232 u64 64),Z6678,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u29 Z1267 29),Z4670,Z7612,(R u29 Z1267 29)⟩,⟨Z2146,Z5388,Z2146,Z2146⟩,⟨Z2736,Z5870,Z2736,Z2736⟩,⟨Z3464,(R Z6809 u68 68),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z441 65),Z3773,(R (R Z7010 u70 70) u104 104),(R u65 Z441 65)⟩,⟨(R u93 Z1488 93),(R (R Z5127 u14 14) u78 78),(R Z7851 u64 64),(R u93 Z1488 93)⟩,⟨Z2280,Z5538,Z2280,Z2280⟩,⟨Z2958,Z6216,Z2958,Z2958⟩⟩,⟨⟨Z883,(R (R Z4152 u14 14) u78 78),(R Z7187 u64 64),Z883⟩,⟨Z1735,Z5209,Z1735,Z1735⟩,⟨(R (R Z2461 u16 16) u64 64),Z5650,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3052,(R Z6568 u64 64),Z3052,Z3052⟩⟩,⟨⟨Z1114,Z4419,Z7494,Z1114⟩,⟨Z1937,Z5322,Z1937,Z1937⟩,⟨(R u113 Z2604 113),Z5770,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3293,(R (R Z6718 u68 68) u70 70),Z3293,Z3293⟩⟩,⟨⟨Z1342,(R (R Z5058 u14 14) u78 78),(R Z7741 u104 104),Z1342⟩,⟨Z2174,Z5415,Z2174,Z2174⟩,⟨Z2776,(R Z5980 u68 68),Z2776,Z2776⟩,⟨Z3531,(R (R Z6848 u68 68) u104 104),Z3531,Z3531⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34130 ok34130)
