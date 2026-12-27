import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s21753 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008916277358034960) (lf 57349) (lf 57349)) (node (lf 88255274414894044227608610) (lf 747682760361295894) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 57730333745223) (lf 114362497499206) (lf 57730333745223) (lf 57730333745223)) (lf 16577896665)) (node (node (lf 79791760533807327459983364) (lf 819741997224230942) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1062952877763625100) (lf 1130504672680280102) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 15101206673) (lf 3359007)) (node (node (lf 1140973581) (lf 1008906384169156660) (lf 1140973581) (lf 1140973581)) (node (lf 65424767508519) (lf 1107994370387132486) (lf 65424767508519) (lf 65424767508519)) (lf 1827031) (lf 3449251)) (node (node (lf 100615985488007) (lf 1130511268005314572) (lf 100615985488007) (lf 100615985488007)) (node (lf 12685058221) (lf 90169349013516) (lf 12685058221) (lf 12685058221)) (lf 16040927463) (lf 15032934440))) (node (node (node (lf 7158066364012550996100) (lf 1143997876691861528) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 1130538756467507222) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 110514274869385) (lf 135255903092846) (lf 110514274869385) (lf 110514274869385)) (lf 15638143161)) (node (node (lf 900803498022609028) (lf 864785690750451752) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 3154485289) (lf 1130538757541249062) (lf 3154485289) (lf 3154485289)) (lf 1098997070630109332) (lf 3391797)) (node (node (lf 114358941237388) (lf 1008923977697640520) (lf 114358941237388) (lf 114358941237388)) (node (lf 9076653869361651826838) (lf 1130533263338471512) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 827427) (lf 774698305241579536)) (node (node (lf 31337759285257) (lf 140754333827084) (lf 31337759285257) (lf 31337759285257)) (node (lf 17114341567) (lf 7305793436785970806798) (lf 17114341567) (lf 17114341567)) (lf 892973) (lf 123157382455348))) (node (node (node (lf 10000375941) (lf 1008911879848329240) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241161) (lf 16846225512) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262142083443769540) (lf 8781695104366632828964) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 141304358772929)) (node (node (lf 9731940485) (lf 123157382332456) (lf 9731940485) (lf 9731940485)) (node (lf 4362412049) (lf 1130537659237564472) (lf 4362412049) (lf 4362412049)) (lf 8191327264458147414166) (lf 3178821)) (node (node (lf 117108257235091) (lf 1130494775062216712) (lf 117108257235091) (lf 117108257235091)) (node (lf 12416639157) (lf 140754334613612) (lf 12416639157) (lf 12416639157)) (lf 1990851) (lf 116558433640472)) (node (node (lf 972878684850667668) (lf 1044920335231418382) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1614019) (lf 7305649325995941199894) (lf 1614019) (lf 1614019)) (lf 893033) (lf 684626310882066448))) (node (node (node (lf 4765048839) (lf 900815593455288366) (lf 4765048839) (lf 4765048839)) (node (lf 11611234443) (lf 891802896575283236) (lf 11611234443) (lf 11611234443)) (node (lf 14966907023) (lf 1153049061915164752) (lf 14966907023) (lf 14966907023)) (lf 3211529)) (node (node (lf 96216999387275) (lf 954862088592195628) (lf 96216999387275) (lf 96216999387275)) (node (lf 93089501971846011145191444) (lf 1130537660042870852) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 15101272277) (lf 3211609)) (node (node (lf 47830836387863) (lf 1098963530357309448) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564827) (lf 134149546344456) (lf 1564827) (lf 1564827)) (lf 16443613413) (lf 810734798842003486)) (node (node (lf 157234323775502) (lf 891797948303196180) (lf 157234323775502) (lf 157234323775502)) (node (lf 98531217821732469624815622) (lf 17181212708) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1103514964915290292) (lf 123154966315024)))) (node (node (node (node (lf 548871) (lf 900805697582202904) (lf 548871) (lf 548871)) (node (lf 125906229502117) (lf 1130511268676403222) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874309) (lf 118761215164496) (lf 57729796874309) (lf 57729796874309)) (lf 16577798361)) (node (node (lf 79791760605869320014209028) (lf 1008901984646184990) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 7449468943) (lf 1130512369261789222) (lf 7449468943) (lf 7449468943)) (lf 14295916691) (lf 3178789)) (node (node (lf 5435957263) (lf 7379562420672666271798) (lf 5435957263) (lf 5435957263)) (node (lf 93696104730989123407855638) (lf 972891879123910736) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1826975) (lf 3416479)) (node (node (lf 7895918115861830975622) (lf 972862741059141644) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362592303) (lf 8560027917512914272268) (lf 4362592303) (lf 4362592303)) (lf 16040911047) (lf 864785697394393132))) (node (node (node (lf 2483101701) (lf 7895981166252251250712) (lf 2483101701) (lf 2483101701)) (node (lf 1035923583015338118) (lf 16845684774) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107668906183) (lf 6789149506826970382372) (lf 128107668906183) (lf 128107668906183)) (lf 2056435)) (node (node (lf 765696608578928779) (lf 1144008871808172072) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 4362461225) (lf 1130511270958104632) (lf 4362461225) (lf 4362461225)) (lf 48934106488855) (lf 3178809)) (node (node (lf 1543675923) (lf 1130480481410842632) (lf 1543675923) (lf 1543675923)) (node (lf 31339772813353) (lf 1130538760896692312) (lf 31339772813353) (lf 31339772813353)) (lf 106994141370981130044981282) (lf 810727102260609040)) (node (node (lf 10330573028832560988180) (lf 16845488142) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12819226783) (lf 118757188632596) (lf 12819226783) (lf 12819226783)) (lf 1957999) (lf 116561117995072))) (node (node (node (lf 13221666949) (lf 1008916277894905880) (lf 13221666949) (lf 13221666949)) (node (lf 31338833158153) (lf 16846274670) (lf 31338833158153) (lf 31338833158153)) (node (lf 15906513093) (lf 7674728341350577111096) (lf 15906513093) (lf 15906513093)) (lf 3187075)) (node (node (lf 95118293049477) (lf 123157516566568) (lf 95118293049477) (lf 95118293049477)) (node (lf 3691421747) (lf 891820488761327684) (lf 3691421747) (lf 3691421747)) (lf 9076798001593970114710) (lf 3293509)) (node (node (lf 117108257235077) (lf 1130511267736879112) (lf 117108257235077) (lf 117108257235077)) (node (lf 106115288703129) (lf 9076428662987640897544) (lf 106115288703129) (lf 106115288703129)) (lf 7852597349) (lf 13087506472)) (node (node (lf 1286299) (lf 1130538755930636302) (lf 1286299) (lf 1286299)) (node (lf 1459205866317692932) (lf 8560226081394077073430) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 16577896691) (lf 963856091828633616))) (node (node (node (lf 13355786375) (lf 123157517402166) (lf 13355786375) (lf 13355786375)) (node (lf 3020201997) (lf 1044925283906158628) (lf 3020201997) (lf 3020201997)) (lf 130855843971214) (lf 3195149)) (node (node (lf 9731956871) (lf 7896107278036934131756) (lf 9731956871) (lf 9731956871)) (node (lf 134702591025317) (lf 140754334285892) (lf 134702591025317) (lf 134702591025317)) (lf 14564270233) (lf 3318163)) (node (node (lf 47832447049751) (lf 140747891343368) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056371) (lf 7674674271766769500168) (lf 2056371) (lf 2056371)) (lf 16443547813) (lf 116558836293662)) (node (node (lf 999903581552459926) (lf 972862741596012564) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15503909063) (lf 135251071254566) (lf 15503909063) (lf 15503909063)) (lf 17114783987) (lf 7895981161854204739600)))) (node (node (node (node (lf 1204357) (lf 1008893188150378520) (lf 1204357) (lf 1204357)) (node (lf 1026919682161262724) (lf 1130517865746268182) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729259970569) (lf 17181573200) (lf 57729259970569) (lf 57729259970569)) (lf 17248985305)) (node (node (lf 84122371432581) (lf 7896107270340352737310) (lf 84122371432581) (lf 84122371432581)) (node (lf 105015105872015) (lf 1130522264866586662) (lf 105015105872015) (lf 105015105872015)) (lf 119311307530437) (lf 3309861)) (node (node (lf 5435957257) (lf 963886880704348214) (lf 5435957257) (lf 5435957257)) (node (lf 135802102669479) (lf 1130533262801600592) (lf 135802102669479) (lf 135802102669479)) (lf 141302345490641) (lf 3506559)) (node (node (lf 7896026205551422750854) (lf 1062934733606715404) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228309023) (lf 90169483231246) (lf 4228309023) (lf 4228309023)) (lf 15503777959) (lf 123158389948460))) (node (node (node (lf 4630618117) (lf 1008901984243531800) (lf 4630618117) (lf 4630618117)) (node (lf 31338833174565) (lf 16845930564) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912455598217) (lf 1153022670682914852) (lf 114912455598217) (lf 114912455598217)) (lf 210015244697662)) (node (node (lf 9887652990688889487364) (lf 900815587817930792) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 532527) (lf 1130517868027969592) (lf 532527) (lf 532527)) (lf 1540295949585793046) (lf 3391803)) (node (node (lf 14161207443) (lf 1130484879457419272) (lf 14161207443) (lf 14161207443)) (node (lf 31339772715033) (lf 1071984265065775208) (lf 31339772715033) (lf 31339772715033)) (lf 1876163) (lf 963877532305375248)) (node (node (lf 101715094462601) (lf 828747553117241358) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115624304824) (lf 108861718052886) (lf 106115624304824) (lf 106115624304824)) (lf 17114718383) (lf 123158724673603))) (node (node (node (lf 1543577607) (lf 1144037460855996440) (lf 1543577607) (lf 1543577607)) (node (lf 7046897705) (lf 16846340214) (lf 7046897705) (lf 7046897705)) (node (lf 15839396036) (lf 7674737355146901635140) (lf 15839396036) (lf 15839396036)) (lf 3260675)) (node (node (lf 6346382602072256233604) (lf 963880277192015912) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16308953267) (lf 972885282054144068) (lf 16308953267) (lf 16308953267)) (lf 1549287205854838808) (lf 3227975)) (node (node (lf 6641530511650192507012) (lf 1130517864806744072) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1414164371881738282) (lf 8559964864919107715080) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 7315693605) (lf 109964250284104)) (node (node (lf 103914386137229) (lf 16845537300) (lf 103914386137229) (lf 103914386137229)) (node (lf 14295834821) (lf 108862657576996) (lf 14295834821) (lf 14295834821)) (lf 2007157) (lf 1008893187613507600))) (node (node (node (lf 11208417415) (lf 963880281889751112) (lf 11208417415) (lf 11208417415)) (node (lf 130303739125925) (lf 1071946881670430756) (lf 130303739125925) (lf 130303739125925)) (lf 1712329) (lf 3211535)) (node (node (lf 10671480971) (lf 1008905284254859310) (lf 10671480971) (lf 10671480971)) (node (lf 6936804533563976614036) (lf 1130522267014070342) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1826971) (lf 3211625)) (node (node (lf 118207768879251) (lf 698140415009931276) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362575925) (lf 7674728314962298044424) (lf 4362575925) (lf 4362575925)) (lf 7986815079) (lf 107214061027368)) (node (node (lf 319523) (lf 1071941933398343700) (lf 319523) (lf 319523)) (node (lf 1646665) (lf 135252279214136) (lf 1646665) (lf 1646665)) (lf 16577781975) (lf 1008901983706660880)))) (node (node (node (node (lf 1335431) (lf 864774695634141208) (lf 1335431) (lf 1335431)) (node (lf 30239321546759) (lf 1130533258909286422) (lf 30239321546759) (lf 30239321546759)) (node (lf 57730333745161) (lf 130857453863016) (lf 57730333745161) (lf 57730333745161)) (lf 16443449529)) (node (node (lf 7379382255801213173892) (lf 1144037461258649630) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1071961176664260774) (lf 1130533259983028262) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 119311307415701) (lf 3227943)) (node (node (lf 114908697043081) (lf 1008916280579260480) (lf 114908697043081) (lf 114908697043081)) (node (lf 7010591510958326464662) (lf 1130538760359821392) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 140752589668560) (lf 711647910458277904)) (node (node (lf 48929945346069) (lf 1130537656284774412) (lf 48929945346069) (lf 48929945346069)) (node (lf 8523341855) (lf 7231862345302922264590) (lf 8523341855) (lf 8523341855)) (lf 128108541542600) (lf 900815587818102830))) (node (node (node (lf 9463472261) (lf 1008905282778464280) (lf 9463472261) (lf 9463472261)) (node (lf 2751782921) (lf 16846028880) (lf 2751782921) (lf 2751782921)) (node (lf 128107668971721) (lf 9076680879959936892964) (lf 128107668971721) (lf 128107668971721)) (lf 9445881521099197104318)) (node (node (lf 95118293049483) (lf 819754091852234792) (lf 95118293049483) (lf 95118293049483)) (node (lf 368681) (lf 1130531062167699512) (lf 368681) (lf 368681)) (lf 119311441649815) (lf 3408193)) (node (node (lf 29138736029701) (lf 16845438984) (lf 29138736029701) (lf 29138736029701)) (node (lf 35737953443865) (lf 1130538761970434152) (lf 35737953443865) (lf 35737953443865)) (lf 1892547) (lf 85772108062744)) (node (node (lf 119307280490633) (lf 1130512367651176462) (lf 119307280490633) (lf 119307280490633)) (node (lf 140750441922744) (lf 135249997512726) (lf 140750441922744) (lf 140750441922744)) (lf 7449944145) (lf 139652204838979))) (node (node (node (lf 2617368583) (lf 15033663528) (lf 2617368583) (lf 2617368583)) (node (lf 3154485291) (lf 1130494776941264932) (lf 3154485291) (lf 3154485291)) (node (lf 14966988999) (lf 1153035867104346182) (lf 14966988999) (lf 14966988999)) (lf 3350935)) (node (node (lf 9961376916589078724614) (lf 7084333445201925619756) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 31339638464533) (lf 1130533261996294212) (lf 31339638464533) (lf 31339638464533)) (lf 119311441764505) (lf 3424599)) (node (node (lf 1237015) (lf 1130531058946473992) (lf 1237015) (lf 1237015)) (node (lf 1548443) (lf 107761266884616) (lf 1548443) (lf 1548443)) (lf 15906709733) (lf 15033663523)) (node (node (lf 846763051944411276) (lf 1130494775867523092) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1630279) (lf 129753378816036) (lf 1630279) (lf 1630279)) (lf 16443662549) (lf 864770297587630096))) (node (node (node (lf 1122313) (lf 123159664885846) (lf 1122313) (lf 1122313)) (node (lf 1062952877763674276) (lf 1107975678689460260) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 14027399313) (lf 3162391)) (node (node (lf 11745353871) (lf 1008916279371300910) (lf 11745353871) (lf 11745353871)) (node (lf 9002857884217955877012) (lf 1071965573368102982) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 15101321431) (lf 3277173)) (node (node (lf 118207768879239) (lf 1130493675819008012) (lf 118207768879239) (lf 118207768879239)) (node (lf 499757) (lf 1153030365385375752) (lf 499757) (lf 499757)) (lf 7449927719) (lf 107215269134376)) (node (node (lf 1466531) (lf 10403102742) (lf 1466531) (lf 1466531)) (node (lf 40136939708425) (lf 118760409858116) (lf 40136939708425) (lf 40136939708425)) (lf 140204310192311) (lf 1008906381753237520))))) (node (node (node (node (node (lf 90117) (lf 123159530569744) (lf 90117) (lf 90117)) (node (lf 88255274378863047984037892) (lf 1130494776001740822) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933166964745) (lf 127556637229126) (lf 48933166964745) (lf 48933166964745)) (lf 17249001705)) (node (node (lf 79791760605864921497911300) (lf 900806791724859422) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1433647) (lf 882796796832153638) (lf 1433647) (lf 1433647)) (lf 123709085524113) (lf 3408159)) (node (node (lf 44531361898509) (lf 954873084245508148) (lf 44531361898509) (lf 44531361898509)) (node (lf 65424767508503) (lf 1130538759688732742) (lf 65424767508503) (lf 65424767508503)) (lf 17114587351) (lf 3187075)) (node (node (lf 118208171532423) (lf 891797947766325260) (lf 118208171532423) (lf 118208171532423)) (node (lf 12685058205) (lf 135249326424076) (lf 12685058205) (lf 12685058205)) (lf 16577798375) (lf 15033983016))) (node (node (node (lf 1089541) (lf 6420241640352802766872) (lf 1089541) (lf 1089541)) (node (lf 100617059360903) (lf 11007123492) (lf 100617059360903) (lf 100617059360903)) (node (lf 119311039013063) (lf 17181818990) (lf 119311039013063) (lf 119311039013063)) (lf 1153056760913527000)) (node (node (lf 1138699) (lf 900814488306286632) (lf 1138699) (lf 1138699)) (node (lf 4362461229) (lf 140748629696550) (lf 4362461229) (lf 4362461229)) (lf 1098995421161226388) (lf 3359031)) (node (node (lf 114358941237384) (lf 1144037464077221960) (lf 114358941237384) (lf 114358941237384)) (node (lf 9076653868811560468630) (lf 1071975468972752984) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 942183) (lf 783715955024183312)) (node (node (lf 48929945329673) (lf 698140415144149006) (lf 48929945329673) (lf 48929945329673)) (node (lf 12819292335) (lf 82473304375316) (lf 12819292335) (lf 12819292335)) (lf 15906726061) (lf 123158390014004))) (node (node (node (lf 11074117765) (lf 9371810764144247308312) (lf 11074117765) (lf 11074117765)) (node (lf 3825541157) (lf 15838961772) (lf 3825541157) (lf 3825541157)) (node (lf 7969930299079227113608) (lf 9076843009546522525732) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 17248821441)) (node (node (lf 95118293082253) (lf 864791188308672552) (lf 95118293082253) (lf 95118293082253)) (node (lf 532521) (lf 1130538758749208632) (lf 532521) (lf 532521)) (lf 9076798002144061571222) (lf 3195205)) (node (node (lf 117108525670547) (lf 828747552714588168) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115288719513) (lf 1130537662861443182) (lf 106115288719513) (lf 106115288719513)) (lf 1990819) (lf 123155503407128)) (node (node (lf 7969822186296669536392) (lf 1130531059349127182) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1630403) (lf 8560027923010472411158) (lf 1630403) (lf 1630403)) (lf 893009) (lf 7379382255796850196496))) (node (node (node (lf 9597689991) (lf 123156980531246) (lf 9597689991) (lf 9597689991)) (node (lf 11745452171) (lf 1130512369127571492) (lf 11745452171) (lf 11745452171)) (node (lf 16040648847) (lf 8781713142954398154832) (lf 16040648847) (lf 16040648847)) (lf 3260681)) (node (node (lf 9731956875) (lf 1008905284120641580) (lf 9731956875) (lf 9731956875)) (node (lf 93091568025198314593337380) (lf 1107993270875504708) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 14564368537) (lf 3277145)) (node (node (lf 47832447000599) (lf 1130537656016338952) (lf 47832447000599) (lf 47832447000599)) (node (lf 2056383) (lf 135249057988616) (lf 2056383) (lf 2056383)) (lf 15906676933) (lf 819741998096760862)) (node (node (lf 122606218043535) (lf 1130512368053829652) (lf 122606218043535) (lf 122606218043535)) (node (lf 12027736550504384708614) (lf 101166210285606) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 2023543) (lf 6420241635954756255760)))) (node (node (node (node (lf 155659) (lf 123155772538904) (lf 155659) (lf 155659)) (node (lf 810742502000967812) (lf 891797948437413910) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535120437257) (lf 127557308317776) (lf 44535120437257) (lf 44535120437257)) (lf 16577798329)) (node (node (lf 84122371432583) (lf 1008905283181117470) (lf 84122371432583) (lf 84122371432583)) (node (lf 61026049777679) (lf 936839992360697894) (lf 61026049777679) (lf 61026049777679)) (lf 14430134419) (lf 3195173)) (node (node (lf 1140957193) (lf 7896107283534492270646) (lf 1140957193) (lf 1140957193)) (node (lf 101717107957927) (lf 1130522267685158992) (lf 101717107957927) (lf 101717107957927)) (lf 17114587295) (lf 3359103)) (node (node (lf 7896026205551489900690) (lf 1130522263121756172) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4362592287) (lf 7305793435686459179020) (lf 4362592287) (lf 4362592287)) (lf 16040911015) (lf 963877534184423468))) (node (node (node (lf 4630585349) (lf 1008900884731887640) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981061849222) (lf 12349300792) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119310502125705) (lf 7231871364596804927524) (lf 119310502125705) (lf 119310502125705)) (lf 2056427)) (node (node (lf 1155085) (lf 810743593928343592) (lf 1155085) (lf 1155085)) (node (lf 3154452497) (lf 891813891691561016) (lf 3154452497) (lf 3154452497)) (lf 65426915254295) (lf 3211577)) (node (node (lf 10134659219) (lf 698136016694919176) (lf 10134659219) (lf 10134659219)) (node (lf 31339772813337) (lf 140751985139800) (lf 31339772813337) (lf 31339772813337)) (lf 1892581) (lf 819734301515366416)) (node (node (lf 10330573028832560971784) (lf 738675560569667598) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 17114325167) (lf 135249863294996) (lf 17114325167) (lf 17114325167)) (lf 8523735087) (lf 123158187761728))) (node (node (node (lf 13221798021) (lf 963886878691082264) (lf 13221798021) (lf 13221798021)) (node (lf 57728185999397) (lf 16375832692) (lf 57728185999397) (lf 57728185999397)) (node (lf 14027366541) (lf 8560172056890246201400) (lf 14027366541) (lf 14027366541)) (lf 3195139)) (node (node (lf 10537246853) (lf 900825483422728232) (lf 10537246853) (lf 10537246853)) (node (lf 12282405043) (lf 1130512371275055172) (lf 12282405043) (lf 12282405043)) (lf 1777753) (lf 3342661)) (node (node (lf 117110136316053) (lf 891797947497889800) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953526453) (lf 81372987424776) (lf 12953526453) (lf 12953526453)) (lf 7047258181) (lf 94568940011564)) (node (node (lf 1302683) (lf 140754333843470) (lf 1302683) (lf 1302683)) (node (lf 11953940559313576148996) (lf 91270471270436) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16577880275) (lf 123155772473360))) (node (node (node (lf 10134610055) (lf 900825489059938368) (lf 10134610055) (lf 10134610055)) (node (lf 7315234853) (lf 1130531060825522212) (lf 7315234853) (lf 7315234853)) (lf 130856783577230) (lf 3244301)) (node (node (lf 10671497359) (lf 1008916279237083180) (lf 10671497359) (lf 10671497359)) (node (lf 134702591025301) (lf 936857584546742342) (lf 134702591025301) (lf 134702591025301)) (lf 8265118743802991411352) (lf 3514795)) (node (node (lf 84023517546404981246148614) (lf 140754333794312) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1400987) (lf 8560117987306438590472) (lf 1400987) (lf 1400987)) (lf 15369543845) (lf 123155906060318)) (node (node (lf 999903581552459918) (lf 1130522263658627092) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 14430036103) (lf 17181229094) (lf 14430036103) (lf 14430036103)) (lf 16577880247) (lf 1008900884195016720)))) (node (node (node (node (lf 1335429) (lf 783709901133512728) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 1130522263792844822) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57730333810761) (lf 127557845188696) (lf 57730333810761) (lf 57730333810761)) (lf 17248985273)) (node (node (lf 110511187370117) (lf 1008916278297559070) (lf 110511187370117) (lf 110511187370117)) (node (lf 131404458746023) (lf 1044926383417786406) (lf 131404458746023) (lf 131404458746023)) (lf 119311307530389) (lf 3326245)) (node (node (lf 79724190736521) (lf 1008923976489680950) (lf 79724190736521) (lf 79724190736521)) (node (lf 135802102669463) (lf 1071971070926241872) (lf 135802102669463) (lf 135802102669463)) (lf 141302345441489) (lf 3539327)) (node (node (lf 1253401) (lf 1130533258238197772) (lf 1253401) (lf 1253401)) (node (lf 8523341879) (lf 135249460641806) (lf 8523341879) (lf 8523341879)) (lf 1908841) (lf 864786796906020910))) (node (node (node (lf 2483200005) (lf 9371729699350954491928) (lf 2483200005) (lf 2483200005)) (node (lf 22542605918217) (lf 13288824902) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906181) (lf 7305793448880598712356) (lf 128107668906181) (lf 128107668906181)) (lf 210015244632126)) (node (node (lf 86321394720907) (lf 963865983540641832) (lf 86321394720907) (lf 86321394720907)) (node (lf 385041) (lf 972878684984377400) (lf 385041) (lf 385041)) (lf 119311441748167) (lf 3522875)) (node (node (lf 7748434236364146507923) (lf 698140414741495816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953542185) (lf 1130534363923857512) (lf 35737953542185) (lf 35737953542185)) (lf 1876131) (lf 123154966536208)) (node (node (lf 119307280507017) (lf 882790748645785614) (lf 119307280507017) (lf 119307280507017)) (node (lf 1153027620231151800) (lf 114359276273686) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1144045712696983726) (lf 117661971955779))) (node (node (node (lf 2617319431) (lf 900806797362266142) (lf 2617319431) (lf 2617319431)) (node (lf 7046766601) (lf 2097307) (lf 7046766601) (lf 7046766601)) (node (lf 13960249484) (lf 8560181070686570725444) (lf 13960249484) (lf 13960249484)) (lf 3285391)) (node (node (lf 1171471) (lf 123158724673576) (lf 1171471) (lf 1171471)) (node (lf 16308920467) (lf 1130522266879852612) (lf 16308920467) (lf 16308920467)) (lf 123709622509781) (lf 3260743)) (node (node (lf 7822122132367603810436) (lf 972862740790706184) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564861) (lf 90169080578056) (lf 1564861) (lf 1564861)) (lf 7852564549) (lf 14228414620)) (node (node (lf 86321998758028) (lf 738675560972320788) (lf 86321998758028) (lf 86321998758028)) (node (lf 13490495621) (lf 114360215797796) (lf 13490495621) (lf 13490495621)) (lf 7852679221) (lf 774698303698042896))) (node (node (node (lf 13355901063) (lf 123158725361736) (lf 13355901063) (lf 13355901063)) (node (lf 130304812884133) (lf 1130534359360454692) (lf 130304812884133) (lf 130304812884133)) (lf 1843409) (lf 3244303)) (node (node (lf 96217938911367) (lf 7379517380278345973806) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002857885867424759972) (lf 1044943975603830854) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 2056403) (lf 3309929)) (node (node (lf 87421443301511) (lf 10403020812) (lf 87421443301511) (lf 87421443301511)) (node (lf 532541) (lf 8560172030501967134728) (lf 532541) (lf 532541)) (lf 7047274567) (lf 98966985670696)) (node (node (lf 1351843) (lf 1130537656821645332) (lf 1351843) (lf 1351843)) (node (lf 44535120453701) (lf 17181376568) (lf 44535120453701) (lf 44535120453701)) (lf 16577650871) (lf 7379508356586416799760)))) (node (node (node (node (lf 1597575) (lf 900803493189976088) (lf 1597575) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 1071941933532561430) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912455614661) (lf 135255500439656) (lf 114912455614661) (lf 114912455614661)) (lf 17248887001)) (node (node (lf 900799099506311300) (lf 783720896249823272) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1071952929991475342) (lf 1071947981182058534) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 134704470204565) (lf 3309863)) (node (node (lf 79724123619464) (lf 963886881375436864) (lf 79724123619464) (lf 79724123619464)) (node (lf 9076653869361651925158) (lf 140751448268880) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 140752589619408) (lf 89619861667856)) (node (node (lf 31337759301641) (lf 1107970729880502284) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953575607) (lf 7305649321597894688782) (lf 12953575607) (lf 12953575607)) (lf 7449976939) (lf 123156980588590))) (node (node (node (lf 10000343173) (lf 7084369463003828371480) (lf 10000343173) (lf 10000343173)) (node (lf 7046766631) (lf 14496784472) (lf 7046766631) (lf 7046766631)) (node (lf 119311039013001) (lf 7969885242734605287460) (lf 119311039013001) (lf 119311039013001)) (lf 9408965512754617893054)) (node (node (lf 10537246859) (lf 864790088797028392) (lf 10537246859) (lf 10537246859)) (node (lf 4362444817) (lf 1130533261190987832) (lf 4362444817) (lf 4362444817)) (lf 118211661586583) (lf 3440961)) (node (node (lf 10182836929063844724740) (lf 738675560167014408) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11511025036863824265240) (lf 140754334580840) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 1892515) (lf 711652308504789016)) (node (node (lf 119309428007049) (lf 936833944174329870) (lf 119309428007049) (lf 119309428007049)) (node (lf 140750441906360) (lf 17181098006) (lf 140750441906360) (lf 140750441906360)) (lf 909417) (lf 123159664312387))) (node (node (node (lf 4764852231) (lf 900814493943660588) (lf 4764852231) (lf 4764852231)) (node (lf 3020251147) (lf 828752501791981604) (lf 3020251147) (lf 3020251147)) (node (lf 16040730823) (lf 1153049061244076102) (lf 16040730823) (lf 16040730823)) (lf 3449251)) (node (node (lf 9961448974183116652550) (lf 7379481350381815316524) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 64325255864357) (lf 1071964473856475204) (lf 64325255864357) (lf 64325255864357)) (lf 123709622509769) (lf 3490135)) (node (node (lf 17044108140563) (lf 1130533257969762312) (lf 17044108140563) (lf 17044108140563)) (node (lf 2056381) (lf 108860778528776) (lf 2056381) (lf 2056381)) (lf 16443580645) (lf 15033663555)) (node (node (lf 1302559) (lf 1130504671472320532) (lf 1302559) (lf 1302559)) (node (lf 12027736550504451858498) (lf 130852890460196) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 16443662517) (lf 900799095143464976))) (node (node (node (lf 22541666230281) (lf 139653010391166) (lf 22541666230281) (lf 22541666230281)) (node (lf 1062944631225090188) (lf 1130538757407031332) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 15101206673) (lf 3326231)) (node (node (lf 6420178585566483398790) (lf 963886880167477294) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9002857885867424645268) (lf 1130534361642156102) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1843423) (lf 3252619)) (node (node (lf 118209782161559) (lf 747682759690207244) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953559221) (lf 8560226073697495678984) (lf 12953559221) (lf 12953559221)) (lf 7986798663) (lf 109962102112296)) (node (node (lf 1351717) (lf 16845553686) (lf 1351717) (lf 1351717)) (node (lf 48933703852103) (lf 127556503011396) (lf 48933703852103) (lf 48933703852103)) (lf 9372058511608756486326) (lf 7896071233846752313360))))) (node (node (node (node (node (lf 90119) (lf 1144037460319125520) (lf 90119) (lf 90119)) (node (lf 88255274414891845003001860) (lf 1130504671606538262) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729259986953) (lf 135253218738246) (lf 57729259986953) (lf 57729259986953)) (lf 17249001689)) (node (node (lf 79791760605869319544422404) (lf 123155905839134) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3154436111) (lf 1130511269750145062) (lf 3154436111) (lf 3154436111)) (lf 14430150867) (lf 3440927)) (node (node (lf 1140973577) (lf 7896107282434980642868) (lf 1140973577) (lf 1140973577)) (node (lf 65424633159703) (lf 140750777180230) (lf 65424633159703) (lf 65424633159703)) (lf 14967038111) (lf 3219847)) (node (node (lf 118209782210711) (lf 1130512367516958732) (lf 118209782210711) (lf 118209782210711)) (node (lf 12684992669) (lf 7231862344203410636812) (lf 12684992669) (lf 12684992669)) (lf 15638257863) (lf 783720904101576748))) (node (node (node (lf 872488965) (lf 7084324427007554584600) (lf 872488965) (lf 872488965)) (node (lf 819750800901554310) (lf 16845668388) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 128107132035271) (lf 135256305746036) (lf 128107132035271) (lf 128107132035271)) (lf 1108019664322756792)) (node (node (lf 1006739467) (lf 963864884028997672) (lf 1006739467) (lf 1006739467)) (node (lf 3154485265) (lf 140754334040102) (lf 3154485265) (lf 3154485265)) (lf 1761367) (lf 3424567)) (node (node (lf 114358941221000) (lf 139653010849918) (lf 114358941221000) (lf 114358941221000)) (node (lf 1515577) (lf 1130534362850115672) (lf 1515577) (lf 1515577)) (lf 843843) (lf 783705504496336912)) (node (node (lf 48932092846101) (lf 1130485979371716622) (lf 48932092846101) (lf 48932092846101)) (node (lf 12819292319) (lf 90169885884436) (lf 12819292319) (lf 12819292319)) (lf 15906676909) (lf 123157517459510))) (node (node (node (lf 13221601413) (lf 954873082366459928) (lf 13221601413) (lf 13221601413)) (node (lf 2751766537) (lf 16846258284) (lf 2751766537) (lf 2751766537)) (node (lf 8560226109437932765320) (lf 8560118003799113007142) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 141304291655872)) (node (node (lf 10537279629) (lf 900819985864507432) (lf 10537279629) (lf 10537279629)) (node (lf 335889) (lf 140749837656120) (lf 335889) (lf 335889)) (lf 9076770979996205891734) (lf 3227973)) (node (node (lf 86321931657349) (lf 1130504670667014152) (lf 86321931657349) (lf 86321931657349)) (node (lf 12953526455) (lf 140754334629998) (lf 12953526455) (lf 12953526455)) (lf 8929278100447367282850) (lf 86871888125982)) (node (node (lf 972878684850667656) (lf 1071941932995690510) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1728707) (lf 7674728322658879438870) (lf 1728707) (lf 1728707)) (lf 860241) (lf 1008889889078575120))) (node (node (node (lf 10134560903) (lf 900818891990171700) (lf 10134560903) (lf 10134560903)) (node (lf 1417261) (lf 972867689868099620) (lf 1417261) (lf 1417261)) (node (lf 130856783577286) (lf 8781713156148537688168) (lf 130856783577286) (lf 130856783577286)) (lf 3293449)) (node (node (lf 87420906365063) (lf 1008906383632285740) (lf 87420906365063) (lf 87420906365063)) (node (lf 101716973740197) (lf 1130538759554515012) (lf 101716973740197) (lf 101716973740197)) (lf 15101272265) (lf 3293529)) (node (node (lf 30238650327059) (lf 1107970729612066824) (lf 30238650327059) (lf 30238650327059)) (node (lf 1466539) (lf 17180983304) (lf 1466539) (lf 1466539)) (lf 15906676901) (lf 900806791724818462)) (node (node (lf 855771350710796430) (lf 936833944576983060) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 14430052551) (lf 127554489745446) (lf 14430052551) (lf 14430052551)) (lf 69826975031351) (lf 7084324422609508073488)))) (node (node (node (node (lf 77978150488493595035746308) (lf 711652306692849688) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026919682631049378) (lf 1130512368188047382) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57730333745221) (lf 130855843250256) (lf 57730333745221) (lf 57730333745221)) (lf 16577667257)) (node (node (lf 110510650499207) (lf 7379517371482252951582) (lf 110510650499207) (lf 110510650499207)) (node (lf 96218744414351) (lf 1130517866820010022) (lf 96218744414351) (lf 96218744414351)) (lf 16309182611) (lf 3227941)) (node (node (lf 44531361882121) (lf 1008916279908171830) (lf 44531361882121) (lf 44531361882121)) (node (lf 105015777091751) (lf 1044949473161969744) (lf 105015777091751) (lf 105015777091751)) (lf 123710025179345) (lf 3383707)) (node (node (lf 7896026202252887867526) (lf 1044920335097200652) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8523358271) (lf 6051198666989325418510) (lf 8523358271) (lf 8523358271)) (lf 16577781959) (lf 123156846370860))) (node (node (node (lf 1409392645) (lf 9371720692151699734552) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 16845832248) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128106595147913) (lf 8560036937906308562980) (lf 128106595147913) (lf 128106595147913)) (lf 208914994790460)) (node (node (lf 9887652990688889487364) (lf 819750793317302312) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 385065) (lf 1130512370469748792) (lf 385065) (lf 385065)) (lf 65426780905495) (lf 3277113)) (node (node (lf 14161191059) (lf 1130481580922486792) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558569) (lf 140754334449752) (lf 35737953558569) (lf 35737953558569)) (lf 1925349) (lf 864780748316999696)) (node (node (lf 84122774184073) (lf 1130493675953225742) (lf 84122774184073) (lf 84122774184073)) (node (lf 17114325151) (lf 90170020102166) (lf 17114325151) (lf 17114325151)) (lf 16040943791) (lf 116561655914568))) (node (node (node (lf 1105927) (lf 123159530635288) (lf 1105927) (lf 1105927)) (node (lf 57727112224777) (lf 16846323828) (lf 57727112224777) (lf 57727112224777)) (node (lf 15906513037) (lf 8560226100085774745656) (lf 15906513037) (lf 15906513037)) (lf 3219847)) (node (node (lf 11610988677) (lf 123158187737128) (lf 11610988677) (lf 11610988677)) (node (lf 12148170899) (lf 936856485035114564) (lf 12148170899) (lf 12148170899)) (lf 48934106505241) (lf 3162439)) (node (node (lf 117108525670533) (lf 1130512367248523272) (lf 117108525670533) (lf 117108525670533)) (node (lf 12416622745) (lf 7231799291609604079624) (lf 12416622745) (lf 12416622745)) (lf 7047258149) (lf 95668451639342)) (node (node (lf 1269907) (lf 1130485979774369812) (lf 1269907) (lf 1269907)) (node (lf 11953940559313576148996) (lf 101166076067876) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16309182643) (lf 711647908646338576))) (node (node (node (lf 11208351879) (lf 123158188490816) (lf 11208351879) (lf 11208351879)) (node (lf 7315234829) (lf 1062939682415673380) (lf 7315234829) (lf 7315234829)) (lf 130856783495310) (lf 3293453)) (node (node (lf 11745239183) (lf 1008923975818592300) (lf 11745239183) (lf 11745239183)) (node (lf 134702859460757) (lf 1130517868967493702) (lf 134702859460757) (lf 134702859460757)) (lf 1827027) (lf 3342691)) (node (node (lf 87421443301523) (lf 698136016963354636) (lf 87421443301523) (lf 87421443301523)) (node (lf 2056363) (lf 1153022668803866632) (lf 2056363) (lf 2056363)) (lf 1892455) (lf 94568939094056)) (node (node (lf 8191210140077751713934) (lf 1044920335634071572) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15503777927) (lf 118759604551736) (lf 15503777927) (lf 15503777927)) (lf 17114783959) (lf 7084333429808762830864)))) (node (node (node (node (lf 1597573) (lf 810731499300388888) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 1044920335768289302) (lf 1368103) (lf 1368103)) (node (lf 48933703852041) (lf 135254426697816) (lf 48933703852041) (lf 48933703852041)) (lf 16443580633)) (node (node (lf 110511187435657) (lf 963886879093735454) (lf 110511187435657) (lf 110511187435657)) (node (lf 131403384938639) (lf 1130531060959739942) (lf 131403384938639) (lf 131403384938639)) (lf 117112149942421) (lf 3162407)) (node (node (lf 114908697059469) (lf 1144037462869262390) (lf 114908697059469) (lf 114908697059469)) (node (lf 100617327796375) (lf 1130534362313244752) (lf 100617327796375) (lf 100617327796375)) (lf 123709958062288) (lf 684626312694005776)) (node (node (lf 13745439023113) (lf 1071941932861472780) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228243487) (lf 6125057700878335901710) (lf 4228243487) (lf 4228243487)) (lf 13282128667113555558440) (lf 900815587817930787))) (node (node (node (lf 4630683653) (lf 6715425574329711493144) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241189) (lf 16845946950) (lf 57727112241189) (lf 57727112241189)) (node (lf 119310502109321) (lf 7969876235535350530084) (lf 119310502109321) (lf 119310502109321)) (lf 141304358953199)) (node (node (lf 95117487743115) (lf 123156979630120) (lf 95117487743115) (lf 95117487743115)) (node (lf 4362444841) (lf 1130522266074546232) (lf 4362444841) (lf 4362444841)) (lf 119311441748119) (lf 3350935)) (node (node (lf 1220629) (lf 1130485978969063432) (lf 1220629) (lf 1220629)) (node (lf 35737953542169) (lf 1130537662458789992) (lf 35737953542169) (lf 35737953542169)) (lf 1925351) (lf 123158389719056)) (node (node (lf 119309428007063) (lf 1130511268139532302) (lf 119309428007063) (lf 119309428007063)) (node (lf 1153027620231151800) (lf 118757322850326) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7449976937) (lf 117661972848726))) (node (node (node (lf 4764803079) (lf 123155906789406) (lf 4764803079) (lf 4764803079)) (node (lf 57728185999369) (lf 2097403) (lf 57728185999369) (lf 57728185999369)) (node (lf 15839395980) (lf 8560226106682844512324) (lf 15839395980) (lf 15839395980)) (lf 3293443)) (node (node (lf 25840603766799) (lf 1144024264971190312) (lf 25840603766799) (lf 25840603766799)) (node (lf 8929043885775664726162) (lf 1044942876092203076) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 119311441764553) (lf 3293511)) (node (node (lf 7822230218758660702340) (lf 1130522262853320712) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1548467) (lf 91268592222216) (lf 1548467) (lf 1548467)) (lf 7852564517) (lf 14228357187)) (node (node (lf 103364630364308) (lf 1130493676355878932) (lf 103364630364308) (lf 103364630364308)) (node (lf 14295801989) (lf 118758262374436) (lf 14295801989) (lf 14295801989)) (lf 7852564533) (lf 783705503087001616))) (node (node (node (lf 13356032135) (lf 1144024266984898632) (lf 13356032135) (lf 13356032135)) (node (lf 130303739076749) (lf 1098968479434702884) (lf 130303739076749) (lf 130303739076749)) (lf 1712273) (lf 3195157)) (node (node (lf 10671480967) (lf 1008906383766503470) (lf 10671480967) (lf 10671480967)) (node (lf 9002857885867424759956) (lf 1130531063107223622) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1728667) (lf 3285391)) (node (node (lf 118208171548823) (lf 16845471756) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094074925) (lf 7674737322161552801800) (lf 4094074925) (lf 4094074925)) (lf 7047274535) (lf 100059182333987)) (node (node (lf 1368227) (lf 1130538756333289492) (lf 1368227) (lf 1368227)) (node (lf 48933166964805) (lf 108864805060676) (lf 48933166964805) (lf 48933166964805)) (lf 140204310421719) (lf 1008905282241593360)))) (node (node (node (node (lf 1204363) (lf 963853888912687128) (lf 1204363) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 1130537656955863062) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 119310502125765) (lf 17181769832) (lf 119310502125765) (lf 119310502125765)) (lf 17248886969)) (node (node (lf 900803497552822404) (lf 810742494416699432) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1071961176664260750) (lf 1130534359494672422) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1098997070630109380) (lf 3326247)) (node (node (lf 936828446616682632) (lf 963886881912307784) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9076653869361651925142) (lf 1044953871208480856) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 843877) (lf 107212047712272)) (node (node (lf 48929945346057) (lf 1130538755796418572) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953575599) (lf 8560027918612425900046) (lf 12953575599) (lf 12953575599)) (lf 16040960235) (lf 123156979802158))) (node (node (node (lf 11074084997) (lf 7379517368183718068248) (lf 11074084997) (lf 11074084997)) (node (lf 31338833174537) (lf 16846094424) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107132035209) (lf 8560181053094384680996) (lf 128107132035209) (lf 128107132035209)) (lf 17249067233)) (node (node (lf 86321394720901) (lf 900818886352863272) (lf 86321394720901) (lf 86321394720901)) (node (lf 532525) (lf 1071957876786708536) (lf 532525) (lf 532525)) (lf 135804116066455) (lf 3522881)) (node (node (lf 86321931657363) (lf 1130493675550572552) (lf 86321931657363) (lf 86321931657363)) (node (lf 106115288719541) (lf 1130534364192292972) (lf 106115288719541) (lf 106115288719541)) (lf 1925315) (lf 89620398538776)) (node (node (lf 828746454143238280) (lf 972862741193359374) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 565315) (lf 6125057705276382412822) (lf 565315) (lf 565315)) (lf 909393) (lf 139653010448510))) (node (node (node (lf 2617434119) (lf 116559776546860) (lf 2617434119) (lf 2617434119)) (node (lf 7181017131) (lf 1130504672546062372) (lf 7181017131) (lf 7181017131)) (node (lf 14027382927) (lf 8707908152260916215888) (lf 14027382927) (lf 14027382927)) (lf 3547567)) (node (node (lf 9961448981879765196806) (lf 1008901985585709100) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 64325255864341) (lf 1130534361507938372) (lf 64325255864341) (lf 64325255864341)) (lf 15101272279) (lf 3539287)) (node (node (lf 47830433718291) (lf 1071941932593037320) (lf 47830433718291) (lf 47830433718291)) (node (lf 1564851) (lf 114358336749576) (lf 1564851) (lf 1564851)) (lf 15638241477) (lf 15033983132)) (node (node (lf 1288063580368977934) (lf 882790749048438804) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 12027664485213765386246) (lf 134151425392676) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 16443547861) (lf 116557896548368))) (node (node (node (lf 40133852274697) (lf 774706000279437342) (lf 40133852274697) (lf 40133852274697)) (node (lf 1062952877763674252) (lf 140748495478820) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 15101206729) (lf 3424537)) (node (node (lf 1187857) (lf 123159530815534) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 1098987171132375110) (lf 1499191) (lf 1499191)) (lf 17114603743) (lf 3277175)) (node (node (lf 100615985488019) (lf 828747552983023628) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953559213) (lf 1153035862943596552) (lf 12953559213) (lf 12953559213)) (lf 7986798631) (lf 109964249595944)) (node (node (lf 29140078370853) (lf 738675561106538518) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729796874311) (lf 135253084520516) (lf 57729796874311) (lf 57729796874311)) (lf 17249001717) (lf 1008911879311458320))))) (node (node (node (node (node (lf 155655) (lf 85772107841560) (lf 155655) (lf 155655)) (node (lf 88255274414894044026257412) (lf 882790749182656534) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 48933703852101) (lf 17181491270) (lf 48933703852101) (lf 48933703852101)) (lf 17249001657)) (node (node (lf 79791760605869320014209030) (lf 1008900885134540830) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 7449468967) (lf 891803996086911014) (lf 7449468967) (lf 7449468967)) (lf 16309199059) (lf 3490079)) (node (node (lf 44531361898505) (lf 1144037462735044660) (lf 44531361898505) (lf 44531361898505)) (node (lf 93694038668630720082395158) (lf 140754334302278) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 2089183) (lf 3391869)) (node (node (lf 6715326495144419672198) (lf 936833944040112140) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362592311) (lf 7674584201973245181964) (lf 4362592311) (lf 4362592311)) (lf 15638257831) (lf 878297596391964716))) (node (node (node (lf 1409359877) (lf 7379472332187444281368) (lf 1409359877) (lf 1409359877)) (node (lf 1035927981531652258) (lf 11141341222) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 114912455614601) (lf 17181884534) (lf 114912455614601) (lf 114912455614601)) (lf 2089211)) (node (node (lf 9597722763) (lf 123156845396008) (lf 9597722763) (lf 9597722763)) (node (lf 385069) (lf 882806692436803640) (lf 385069) (lf 385069)) (lf 65426915254343) (lf 3506487)) (node (node (lf 1204243) (lf 698134917183275016) (lf 1204243) (lf 1204243)) (node (lf 35737953558581) (lf 1130537661385048152) (lf 35737953558581) (lf 35737953558581)) (lf 843811) (lf 878297594512916496)) (node (node (lf 48932092846089) (lf 10403037198) (lf 48932092846089) (lf 48932092846089)) (node (lf 17114325175) (lf 101165002326036) (lf 17114325175) (lf 17114325175)) (lf 130307833233580) (lf 123157516673078))) (node (node (node (lf 11074183301) (lf 7896107267041817853976) (lf 11074183301) (lf 11074183301)) (node (lf 7046766629) (lf 15973179502) (lf 7046766629) (lf 7046766629)) (node (lf 8560262138234951729288) (lf 8781623047872106397734) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 3162371)) (node (node (lf 11611021453) (lf 963870381587218472) (lf 11611021453) (lf 11611021453)) (node (lf 532497) (lf 140754334187576) (lf 532497) (lf 532497)) (lf 9076798002144061472918) (lf 3260741)) (node (node (lf 117108525703317) (lf 882790748243132424) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416639129) (lf 1130538762775740532) (lf 12416639129) (lf 12416639129)) (lf 1876069) (lf 10940022824)) (node (node (lf 972878684850651272) (lf 1130534357884059662) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1613893) (lf 8560172038198548529174) (lf 1613893) (lf 1613893)) (lf 7986913395) (lf 9371630615761105649680))) (node (node (node (lf 11208302727) (lf 123157383184436) (lf 11208302727) (lf 11208302727)) (node (lf 59926403964965) (lf 1130522264732368932) (lf 59926403964965) (lf 59926403964965)) (lf 122059750949006) (lf 3326217)) (node (node (lf 96216999387271) (lf 1008911881190506540) (lf 96216999387271) (lf 96216999387271)) (node (lf 101716973625493) (lf 140750642962500) (lf 101716973625493) (lf 101716973625493)) (lf 15101272217) (lf 3342681)) (node (node (lf 47830836371475) (lf 1130538755527983112) (lf 47830836371475) (lf 47830836371475)) (node (lf 1466523) (lf 7231952413996934955016) (lf 1466523) (lf 1466523)) (lf 16443547845) (lf 900806791725080606)) (node (node (lf 999886538786652302) (lf 1130517865612050452) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 13490512007) (lf 129753513033766) (lf 13490512007) (lf 13490512007)) (lf 13798700558169410289718) (lf 7379472327789397770256)))) (node (node (node (node (lf 1106053) (lf 7379409281792660979736) (lf 1106053) (lf 1106053)) (node (lf 1026915284114751620) (lf 936833944711200790) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166948361) (lf 135253889826896) (lf 48933166948361) (lf 48933166948361)) (lf 17248985321)) (node (node (lf 110511187370119) (lf 1008906382692761630) (lf 110511187370119) (lf 110511187370119)) (node (lf 131403384971431) (lf 972868789379727398) (lf 131403384971431) (lf 131403384971431)) (lf 8929188018558074372242) (lf 3260709)) (node (node (lf 5435957261) (lf 9371846809433940754486) (lf 5435957261) (lf 5435957261)) (node (lf 101717107859607) (lf 1130531063778312272) (lf 101717107859607) (lf 101717107859607)) (lf 141302345490649) (lf 3441023)) (node (node (lf 7896026205551489900678) (lf 1130531059214909452) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4228309039) (lf 6051207674188580175886) (lf 4228309039) (lf 4228309039)) (lf 16577781927) (lf 123156845584428))) (node (node (node (lf 2483134469) (lf 7084333434206809341976) (lf 2483134469) (lf 2483134469)) (node (lf 2751782949) (lf 13154607172) (lf 2751782949) (lf 2751782949)) (node (lf 128107132035269) (lf 8560118002699601379364) (lf 128107132035269) (lf 128107132035269)) (lf 2089087)) (node (node (lf 1206973497100812292) (lf 864786790262095912) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 4362461201) (lf 936849887965347896) (lf 4362461201) (lf 4362461201)) (lf 1540279456911376406) (lf 3359035)) (node (node (lf 12013723795) (lf 698139315229851656) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558553) (lf 1130533264412213352) (lf 35737953558553) (lf 35737953558553)) (lf 1990885) (lf 116559172468752)) (node (node (lf 101715094462613) (lf 747682759824424974) (lf 101715094462613) (lf 101715094462613)) (node (lf 1441187619047702584) (lf 101165136543766) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16040911023) (lf 963880277192015939))) (node (node (node (lf 1006706695) (lf 1008923974476415000) (lf 1006706695) (lf 1006706695)) (node (lf 3825541129) (lf 16510050422) (lf 3825541129) (lf 3825541129)) (node (lf 15906414733) (lf 1153049060304551992) (lf 15906414733) (lf 15906414733)) (lf 3227907)) (node (node (lf 11611119757) (lf 116561654906920) (lf 11611119757) (lf 11611119757)) (node (lf 12282388627) (lf 1130517868833275972) (lf 12282388627) (lf 12282388627)) (lf 189121973370952) (lf 3211591)) (node (node (lf 117110136348821) (lf 936833943771676680) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953526425) (lf 7674521149379438624776) (lf 12953526425) (lf 12953526425)) (lf 7315693637) (lf 100066027659318)) (node (node (lf 1269899) (lf 10403086356) (lf 1269899) (lf 1269899)) (node (lf 1459221259480481796) (lf 107763145932836) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 9224480056519836713138) (lf 6346391609265000529936))) (node (node (node (lf 13355835527) (lf 116561655595080) (lf 13355835527) (lf 13355835527)) (node (lf 59926403915789) (lf 1130533259848810532) (lf 59926403915789) (lf 59926403915789)) (lf 1712209) (lf 3162383)) (node (node (lf 96217938911371) (lf 1144037462198173740) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702322458773) (lf 972886381565771846) (lf 134702322458773) (lf 134702322458773)) (lf 2056415) (lf 3178857)) (node (node (lf 100615582834835) (lf 698139315498287116) (lf 100615582834835) (lf 100615582834835)) (node (lf 9224227824150015983770) (lf 7305793433487435923464) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 7449944167) (lf 95668450738216)) (node (node (lf 303139) (lf 1130531059751780372) (lf 303139) (lf 303139)) (node (lf 8486466154191170060422) (lf 127555697705016) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 17114783927) (lf 7379481334988652527632)))) (node (node (node (node (lf 1204359) (lf 819738698689347608) (lf 1204359) (lf 1204359)) (node (lf 30239724216359) (lf 1130531059885998102) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729796874249) (lf 17181638744) (lf 57729796874249) (lf 57729796874249)) (lf 16443580601)) (node (node (lf 684626317392527492) (lf 1008923974879068190) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 855780147877691534) (lf 1062940781927301158) (lf 855780147877691534) (lf 855780147877691534)) (lf 134704738771141) (lf 3211559)) (node (node (lf 114908697059465) (lf 954873085050814528) (lf 114908697059465) (lf 114908697059465)) (node (lf 135801968320663) (lf 1130537660848177232) (lf 135801968320663) (lf 135801968320663)) (lf 140752589668568) (lf 89620667826192)) (node (node (lf 31337759301653) (lf 1130534357749841932) (lf 31337759301653) (lf 31337759301653)) (node (lf 8523341871) (lf 6789140487533087719438) (lf 8523341871) (lf 8523341871)) (lf 15638257865) (lf 900815593925050414))) (node (node (node (lf 4630814725) (lf 7084360455804573614104) (lf 4630814725) (lf 4630814725)) (node (lf 3825541159) (lf 13959913552) (lf 3825541159) (lf 3825541159)) (node (lf 128106595131529) (lf 8781532974780047196196) (lf 128106595131529) (lf 128106595131529)) (lf 9445881521099733975230)) (node (node (lf 9731940491) (lf 1144009971319816232) (lf 9731940491) (lf 9731940491)) (node (lf 3020234769) (lf 1044936279022436408) (lf 3020234769) (lf 3020234769)) (lf 135804250415303) (lf 3375425)) (node (node (lf 29138736029715) (lf 10402988040) (lf 29138736029715) (lf 29138736029715)) (node (lf 31339638497305) (lf 1108013062084804712) (lf 31339638497305) (lf 31339638497305)) (lf 1990887) (lf 1143993478645571600)) (node (node (lf 101715094446217) (lf 891797947900542990) (lf 101715094446217) (lf 101715094446217)) (node (lf 140750441922748) (lf 127553416003606) (lf 140750441922748) (lf 140750441922748)) (lf 909421) (lf 15034122307))) (node (node (node (lf 1543626759) (lf 109961632350248) (lf 1543626759) (lf 1543626759)) (node (lf 1400875) (lf 747687708499165220) (lf 1400875) (lf 1400875)) (node (lf 15839297676) (lf 8560226107782356140102) (lf 15839297676) (lf 15839297676)) (lf 3326211)) (node (node (lf 81604190059559036492267526) (lf 139653010145320) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1482805) (lf 1130531062973005892) (lf 1482805) (lf 1482805)) (lf 14564384981) (lf 3342663)) (node (node (lf 7822230220957683957892) (lf 1044920334828765192) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1548459) (lf 101164197019656) (lf 1548459) (lf 1548459)) (lf 6778560549) (lf 117658213859395)) (node (node (lf 103364630364300) (lf 747682760227078164) (lf 103364630364300) (lf 103364630364300)) (node (lf 8412670170696942895236) (lf 127554355527716) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1675403390463279156) (lf 819734300642836496))) (node (node (node (lf 7305658333200028598407) (lf 15034122396) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 846771849111306380) (lf 1130537657895387172) (lf 846771849111306380) (lf 846771849111306380)) (lf 15101206729) (lf 3277077)) (node (node (lf 11745222791) (lf 1008911881324724270) (lf 11745222791) (lf 11745222791)) (node (lf 9002839869819446395028) (lf 1130533262130511942) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 137453853360282) (lf 3195253)) (node (node (lf 100615582834823) (lf 738675560435449868) (lf 100615582834823) (lf 100615582834823)) (node (lf 499765) (lf 8560181037701221892104) (lf 499765) (lf 499765)) (lf 7449927751) (lf 105564055535656)) (node (node (lf 1400995) (lf 140747891441684) (lf 1400995) (lf 1400995)) (node (lf 57729259987013) (lf 114362363281476) (lf 57729259987013) (lf 57729259987013)) (lf 140204310421687) (lf 7379517363785671557136)))) (node (node (node (node (lf 1335443) (lf 123155503185944) (lf 1335443) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 1107970730551590934) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128106595147973) (lf 135255768875116) (lf 128106595147973) (lf 128106595147973)) (lf 17248755897)) (node (node (lf 900803498022609030) (lf 819749693805658152) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1071961176664227982) (lf 1130537658029604902) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 972894631594852500) (lf 3375413)) (node (node (lf 936828446616682632) (lf 123159531028552) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9076626847213796245654) (lf 1130531064315183192) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 942181) (lf 774708755769425936)) (node (node (lf 48932092846103) (lf 140747891376140) (lf 48932092846103) (lf 48932092846103)) (node (lf 12953575583) (lf 9002749776382260445198) (lf 12953575583) (lf 12953575583)) (lf 1941613) (lf 123157383241780))) (node (node (node (lf 13221568645) (lf 1008906382290108440) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999399) (lf 15570526312) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107668906121) (lf 8560262117887677497380) (lf 128107668906121) (lf 128107668906121)) (lf 17249067201)) (node (node (lf 95117487743109) (lf 116560312565800) (lf 95117487743109) (lf 95117487743109)) (node (lf 368657) (lf 1130534360702631992) (lf 368657) (lf 368657)) (lf 9076798002144061571270) (lf 3547567)) (node (node (lf 99516071190675) (lf 747682759421771784) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107974297) (lf 1130537662727225452) (lf 101717107974297) (lf 101717107974297)) (lf 1925283) (lf 900803493190197272)) (node (node (lf 972861642219094152) (lf 1130522263255973902) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 581699) (lf 7231862349700968775702) (lf 581699) (lf 581699)) (lf 7315726417) (lf 139653010145347))) (node (node (node (lf 4764917767) (lf 123156846313516) (lf 4764917767) (lf 4764917767)) (node (lf 11745468587) (lf 882795697320525860) (lf 11745468587) (lf 11745468587)) (node (lf 16040730767) (lf 8781695128555888640080) (lf 16040730767) (lf 16040730767)) (lf 3178761)) (node (node (lf 87420906365067) (lf 7379508371979579588652) (lf 87420906365067) (lf 87420906365067)) (node (lf 64324987297813) (lf 1098986071620747332) (lf 64324987297813) (lf 64324987297813)) (lf 14564384921) (lf 3178841)) (node (node (lf 30238650343447) (lf 1130534357481406472) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564843) (lf 127552476479496) (lf 1564843) (lf 1564843)) (lf 15638241445) (lf 139648446742595)) (node (node (lf 157234323775510) (lf 1130511268542185492) (lf 157234323775510) (lf 157234323775510)) (node (lf 12027736542807803314182) (lf 135250937036836) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16443416757) (lf 963849490866176016))) (node (node (node (lf 79790579942186610048679940) (lf 783713199668396062) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8707709974640019669132) (lf 828753601303609382) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 14027399313) (lf 3522841)) (node (node (lf 9346855575561) (lf 7084369478396991160372) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772698647) (lf 1130537660177088582) (lf 31339772698647) (lf 31339772698647)) (lf 15101321375) (lf 3309943)) (node (node (lf 118208171532435) (lf 882790748511567884) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953559197) (lf 1153049057083326472) (lf 12953559197) (lf 12953559197)) (lf 6912794663) (lf 117660831105064)) (node (node (lf 88253503491431971867082756) (lf 1130493676490096662) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535120453641) (lf 17181474884) (lf 44535120453641) (lf 44535120453641)) (lf 16577896681) (lf 7896107262643771342864))))))
set_option maxRecDepth 524288 in
private def p21753 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35fa6d4c0ff010508b603881f5062e08b26d3c57307bd1b660fa86d89b4b009c0d180849b4712a41f04d4f83e2353a36cc30f0db136862ba8d5c9b3f15246984d6f8b1e35ba668c5b119a1367668180849b1306dc6c44d9b9a0e01fa69cc0731a71124e24984f688c3118427b44bd878601cc25e83ee9b3317cc6ac4d97807e157467984e3013919be381866e9b2b06e46c44d5f8aba357a6c9c0a301b5357e24c8d5e8d5f1c3435783508d5b1ab437a86629b2304a40cc8d8f806a04ea6aec1f1047235726c6c6670d6a1b5c1eec3bf07b9362e17f8d628d870ef40d286c28dcf01843738d629ab307d436c46ff89be0702372c1ad01391b0e01a84d10dc21b9438286e90d861bfc1e6851f0bcd1b9e6ac869c8cf704a40b584d10cf61ad43734d89807602726c3c5f309890f5e1e083d69b0b0f7c6c1c0db0ce61b4268bc6c30e0a018468b4d81806a04a41e6816b0d8219e638186788a43148428e8d7f85fe087a6adcd5b010902260f880889a7316141e184291a7135f629c853b004135ee2bb83de9af301541ef4d7780aa355a6bac51d19fd35ce20f85989ae307d41154d178d9e3442044c57d1a2d021e0438001011135be188822a998706bc6614d5f8782357a6b6c57f19fd35ae23181229a07340c3614d6983a2055a6b3c02b19e135960f8857d060a087a6afc0491abd358e0f8857f043d35862c38cc69abf10cc1eb4d5d850a08726adc6671ab31ad436b8d109aaf0efc2bd84a707c134d617f82dd0d2a34d26aac49902a5354e2ca8d5199d61bba6a7c287043933c61de85530799131e1e1842119e1131626284ed098d353626c84850985352e2e485670a8935260c9809c9a8f159c24b8cf298ef0f0463b4d45860a34d25c3c029004a2e1a6a1c57b095a0f826a0cd3100aa1bcc69fc0850ccb1ba43324d3d836634ee032809c8643163403483ee863f0c7c1ae832099b707bc66d4d3583e234d237dc6990ce71bec33945418a8214dc69cc4b907dd34de00781889a6b15d402e821e97db10fc04f4bb588f6337217dc5ed0bde062a17bc2fb06aa0bda5d4c50107ca12fa5b0c4f90a291b6603a86d88c7313ec28c418f875618e20c5c18f002e062a5a5cb4b16c20b7c5a94ba783e6010c105483b866e0ca4199883a97472e8c5d48bed032e2ed25d1cd35174e067c5d14d35834a06645d74d3382560542698c5730b2934be2b582129a5b125427b4d2b81e20082694c5a908c9349e1d183189a4b04ac0c4452d8a5614b42d94d2389de119a324c57500c2165432486ee840707bc017826f0405348605380fa9a3f140427b4c818396320427b422d8b1e08b268ec39d193d346e27d84648d671c4c1a886bf0d651c06184870f0d4b1c0435241eb875207aa0ebc1c903ad346627f85148def1c1437b4cff80aa33fa68bc301043d34561ce83b08d9b197c324c6490d9a0f7a689c0190a8934462bf83df877e0f7a687c3bf00c20f8237cc6f50df134360d9864c9a170d641b582769a1307d42c585449a0f1af432f44b5826212d42474b4989f6119a114c58b00ce08a2087c10f02222d22682c0830d171a2c681c7050cc1340635e86ee99ff0efc1ef808319fb1b34381865e99f7105c1fe894c99f3097c14b4cf795820b644f94cf580c6119a679c3c1086a33c601f83d687970ef41e54cef877e0f6a676c68919d71c0c3664ce999d22f941178bd699d3091c11d8bca99cf0c044624ce583de080a671c06501313386031806908cd337e1de854b08120f2a66ec4fb0a29336e16c854d0066081266cc54b081a165266bc1f100ba0bfc10e869586761a5438186a899ab04ac0a94cd387a2114a649c39102be077a0f4c1cb03d10eee32d8684877307cc01e856905d20842050c3bb06a60ee204fc0a1001e027a326c065013d192e006864d0c9519f6380867c801300240008c9299a30eac31d4ccf8abe1662666c54d0405332e0fa8228998f07d4663469387861a4a664c1f50b2208a2663c30f045533160fa8587045132d6004800119691b8e65c86aa8ca7194c37184d0998704ac0c6463b8c4e18ea660c6f50d5908960fa8224997f0f040f9804b004132f624284f68ceb1c1433a4cbb938e271427b46c98dd21b2265cc7050d1532de19388148d2712e421183ee8cb3196434940a9839e02a265ac54b0b2a32441e64c9389a2324c1e64cb38dea1b8a658c47308a532be22e845b053932b62d4829c9957163c1154ca983ea08b2653c12f030d3296095818699470e140ea4ca1829a050c0104149828205240104c9f84be0a720f5c509039603e40f546398c4e141c2d88638993b0dfc1db4c9b8d8a19ae37d866a9933072464c46eb82761b1c33bc6f50ced1b6e38286c28db31644115465b8cb61b62353c6db0dd61a9a64cc37f03ad325e36486e90d2132562688c938d861c143704c918d861c143784c8f858e0ac43f74c8d8b3a169a645c25f053132261be83b086930d246354c878196075a642c1f703f20dba641c25f04f9320609881e88d431c243504c7f878a13da63ec2cb18f7097c1c0836e98f30af416387e698ef159c1eb46bd8e061a5232ec65d0d7931d6095802098e7072c0f54c71890a1282383c7090e0d31be35b86818e1a1a02636c7110d0f1bac343470b8e1a1c2a635c37b076131a60e480cf070a075a0eac1c9028e0752633c1c903a9) (ReplayFast.packedGroup 6 0x2e045ed8de5014a0a2c33880da8c13206c468816111050bde40d88d102c62312115c285043903762718bd301ba0bdc5ca80671a8208ac5cc42f781ba18242718bd30c9a188406e8bd309c618242758b8f0c9a377c5cc8d5f171a351c5cf8b9705ee065c16e8237102919365ce86fb1205037627180dd00ce0f8e04e80390242027a06ecb850c1218845e68b850c9a182427184eb17a22f2c5e98bad013e03f411b857f00ae1b5434d8ddd0d62351c6af80dd07c62f7417b8ba502c236ea5c2cda10c9b138c2758bd300d20c846668c2b07de15b45df8057013a027c01f803901fa19345c280a5186e0a2c61c80db060a19cc5c44c399886102461c4c379882102461b4bc1850a30f25dfc22b177d1bee01f8069013918265e98d9f00d2333437d44e3978206ec0dc8d4309c613ac6e98bd10c2a0bdc5d68ba517ba182416e8bcc8c132414256860917bd2f0e1bf8c66978313ac2718d431bad2ef65de805917822f0c11d8d8a9baf2d246f089209abb0e940f246e785fe1b9a3ffc7f702d21ffa6a1c069185633345eb85bb17b530ce01c809a89c72f4c2718dd6985f019c04d44e397a630bc27181b91b3d138e6a18d5d186600e42ae84e307ad36866d08bd29abb30bc619803909d62f4c0e08c3b0aba0f5c6e18617094130be619803917a601a466683ef0a560f5c27186fa98533574617823b185130ce61984528ecb376466f464f81b21d943274dd79bae37765e883f3179d375e0348ccd179e10245eb464f8ce6193a5dfcbc308122efa619cddd1bce30cc6ee8bd31bae377c6f14c339bba30cc6f3c1b90376351c5e98dd702420bdc3f98bcd174a0b745ee4de580b207c45d28b81175a04a401680a50c9530ce5e98dd7186637746f1c12109d61ffc6f0cbd117aa12a45d64c778ac6115224dc49b18ed30ce01f806907de14ac1eb84e309d601a41908c2b07de14ac23584ed007e0f5c6198d890942184c5f04ddf80d233326eec03f1a8615741eb84e31bba01a46cf8bd29bbb00fc090809a9bb7142c0f64d4397a6350c0348da09a872f4c6a18da09bab298453184f69a8700fc2758bd307de0c8429583d71a8606ec37d4d4389c630ce0e0849b0c492e6e28481e68cab195434d44eb89d6350a2adc5590b3113ae27580651ba633342ad80391baa2f4a275c0651ba633342ad803b007e00445e98c33036606240c683a518e613b427f84eb0c2a128a5cccb9b07e62e626ecc6470d81350e032855b0022350a6eac0911baa375e5c88103170137565a4880097131a641104b85971210245c24c2d80b20a142ba821c985716241f74b9d973a0ff45cd4903973a10245cc464d985a1024615455b8ab601943268bcc8df72f5c2098bd481bb0164142821d0df603722adc06517a6027469e81ad1ba633342348d9f1b8616042cc8ba5064a15742ad849f05ee2f7416e89029ba72f4c6e8c5c517ad0bb6176849c9b9f016c6c54d819b0234426e1c4ed08cd36865eb83fd17a1367e5ea83fb17a1365e05980209b1734442bf82851b0130fe27f8c728a3718f428d4c3d81b61bec10e4c3b987a30ec1fe8c3e9b031b5c34e821c9abb094411b8c2c986b162c6654c33986630ec1f98c349867101c1fd8c329a9714241d68c72801b19dc0064d43831206341d2850918e530f620983fb187935062c883ee999b16141f7470d8332360233dc1990cf51c262028d40811315d404447058866365a381c4011b3d1bf60278da08deb014c6ae452180ba1482376c3c11a951ba61df8d428dab01846c546bf83de3332100c1ef0401081e0f7820683ff07bc0ff420583de08121e4c3bd07910f3e1de83ce844307c4110421b83e2086a1f0c3bf07c108760f8821c87c70efc1f146b5881a370a33fc6bf0cfd195e35a86568ccf1ad433346558dd21952358c6e90da919b6374866c86a31c241a846a38e1a1a8a334c6f50df9194638286688c8f1c0c32345298dda14a21a8c6b106a10036328800c8c9f193c00646478c8e003232ac6550019195e32b800c9af7016c6bd44d389a62d822a0c0730a812fb60dd8bec9ac701846b1432187860c826bbc4031aed34be0f98d2e8407154410144b5878a12d2688c0611a21336e1258cda99130e746444cc780e2331a349c0730d2537362c38cce8267073409945cf8c52173a31bc6270c6d089e0fa822683a707240e941d983920762109c1f3042508460f98210841b07cc106420f83e6083a1f7c3c307dd0b560fc82d4891f0f14247420b83e6082a0f3c1cb03cd07b60e581ec83cb072c0f24cab80e232aa668c50719a112f62c684bc9ac301c46b04dcb86ca0d7c18d43db8ae60efc6a983da9b9305b40104db981be00826dac40d1b7119360d8809c850306c4326421f8aea07c46da821e84f709ec1ab82809b8f10341e64dc5814a036a6e1c035079931f621583c3096e0c82149c3a318f908ae01f809c8453019c0fa82290b160a3c149822a9b83019c6b7469d8d6a1a726bfc23f1afd36fe0dc803b1b6d08ae115830b86160dba6dec03f086a34f26ddc2dd102936e601a8cd9192332441e64d35847e34d26dbc0670139022611f80891b6b34042ca4cab83ea0c5c6554303860612b44854db38506036a6d8c1f50622163c1134d6f83ea35ba6d7c2d702750f361de854b079936b625388d09b470efc6d14dab83e2087a6bfc1f10aea)) (q (ReplayFast.packedGroup 6 0x3a3274fc97b12da25dc142826b0f09357654b826d06b20dac13e8a971d3a0d8474782970eda3a3c6ae826d055a1e1274cc1cd039e3a6274ec45f08a935764bd822f047625dc6ae898c9d37341c0414e99841e07cc29880209d2f0e2c1d74e959d1610dc749ce93045e091449f4e9394ae08e449d4e8b9d16091c11d8a569d1729a41178a92952f0d641b5827d1d1e07340e78991152e3a2c01081f314da09a4117876c9d23045c07d4e8f839a073c0fa8e8d80423a2e1e084568f0f15cc67f4785839a073c3c3878500413a260428e1d00aa25b422e89828ca7129c3298d56883b164403a841c98af14142f981850985060e0fb81f5052d05fe0bf8183004105d6282817503cd31561d2818103c92dee62a8b7b07f2315a743c4f909ba1452742c5ef074e141c31b4e8388ea114a14fc5ed0a0618da14dc29f06be0a6a740c14703a539fe2f68cd09cfb03140e94e7b87420ec273cc3eb08cd39de23985149ceb12f46a0831a9ce70e643194e71873a0d222e5c5cb091d39be1878071194932b60698cac9cdb18fc0c74e6b88ea0482734c0c51931399e27e863d0a2d39962d486329cc70e343184e6189c22ed272dc0ed052d16c623d8518817f02fc72d43ab84be03b42d883ab0539397e2d586329cbb0b0c42b4e5b816a0082071c0e3015139662298e578ac60f5a72ac6a70611394e0a584a09ca31a943424e4f8b16089a715c3851c55393624085149c97122409940e78446039c14b4e498aca084271ac37d1c69391e24284c09c8b0d3c050463988f618e2721c4cb176939060a582f49c7f01b40104e3d89f6145a71dc39b068a0ed271cc14f18cd38de27c84dd0a2d38d61ce83b69c670e7414e4e318bca18c2717c6431c5b138428b4e2b8186075a635c39b067a31aa714c0470415389e0ac85e3063908362af820c86870e6c1a183b499fb014c201857f010a33f41f04e258aae374a692c1ad1a4932560d28035192a0f2a711c55f1c4300f41074e1f9bbe10b40bd809c9bbf10b46ef46e39bc60b6c3714e1d809e041403f4e1b8342374434580869c3300dc6f18c9719e1055e0208157039213da63ac06b18e9385e2bf821c9c2b374c0858d049c27147410e4e118cca021a5c2c06d1709383e014810b1a0a37d2706c1a71c17042c0434e098b02333a6cec02b034e3674678476580da1d92703c5750b2935a60208d6902ae32146cb4e05814a086c701c0d702ca192a700c043041d07fe16c81fe9bff16042cc4d738aba35ca6f7c56b1bdd37f6122855505be01fc6fdc68b0409379e0238de69bf3155c5c84d69808235a220ec56b00962f82177c0470ad20bbc10842f7883a0bda6fbc10519fd37d62a68dd29be7009467f4da9804a013c6d44df1897210746a04def80960f5a5cccb99040937b60258c368937012424d4deb805633fa6a7c5791a9d37a613480b09bcf157c6f2c2e70421378e16d8555040937862ab83ca9bbb15dc012810d19fd1b8e371833a97332e6409d4dd99a0e08726ebc071186d338e0d98ce2978301645e04dd3805e09a46724dd1806a36ee16c82049b7310fc01e8d3c9b47017417f8daa978302940808bc09b430fdc02f84e29b3f15a41084d9185960e8c18e417182e204ca6c5c23b050a22c26bfc03d00ce30da6aec55f041d340611d822b1a02336268fc4851a3d354e01b855707960b646a1c6cb0cb2081264dc4eb0d11310e0d680969883339461ccc97079530de2c3855f17c335c466582110526083a5eec56b0421056e0ad8646886300fc218809a97b715ac1074bd583322f3e33484a90ca7194c3694bbf80ca06c404b4bbd807a082a5d6c03f01352e9601a83bd025200346c84b9f8a0211aa5cec069085a026a5ccc6770d1d2e5e01f84370135231e192831f05fe231a5cac6db07952e4601b83ca971f15d4120821c971b15fc03082871b010f2601a83c8971316440768cca970b0a542c58ca8901f04ac6dc8d248ecb0a5461a473f8e7e33ba334c05f1b45179e2e38cf10bce19a436340dd81ba2e42368c39b076519ce02d8d7b0512360a220c133004103765e980dd08822f5421f8dd08a3f13c42334441888204245e9444181ba203c3b283d909962e141e3844100ce161c6b882fd19960a0c1f88be10a3e180c5ef451f80b615ec6ab84a70d9e1b4436986db0ce619a406d85e70006147c1e54b85912203745e7843717ad240e1ec8468912317145e94847868a191240ac39f076d203e5c88bcb17a604243b280dd07e2374c21b8bcf00b6344414286d10ce6036c00186cf0db633c46e78237179a185c5ee47af8a9e0294018826d0162326c1e5476581ba374c2168bd08e7f32cc36946fb86ae075a326c05d1afd0bae175849c89d733ac68844e38ae60f7c2a58d5287c7152c2ca40dd81ba019c27183e282bb15242ca40dd97222f2c0ae84e309d603745d68d110dae1a742bf805b0c9a2e6c32782fd0df51936423864d02d21bee142822082bb05746ef8bd08c9f193c448815f1215193e0b18161111905760ae8b9085ef12641eb415d89d603740ae8bbd09c633a417b464d9736203a0aec0dd09c613ac5e980691856027c04e80fd004600fc01c803b02b90bde17b8d5d0c1105765cd8bad00ae193437d88910ece057432780a517011bee02b8bd71796056c0b08b81179e07c43d780a50ec9193602b873f1796) (q (ReplayFast.packedGroup 6 0xff4346894b0cd6118c3c2892a82b70d641b581cf039a00142118cbf04ee05ac1f881cb0832094c20b84051d122c244c38b8717a62bac0f782691bea118c61586890d22047c4dd84b90cca1c843e780a5009e283c0ad8e1c8847108c20884171599108e4a78409128d05ae211800502d6105c2dd8b1288470014106816b082216ec2248ada82d716ec4ae4005926e094c7588ae7136200940858c35000a1e1c6c24005986a24dc0028eb115ce26c40e781cd03e60f0c01080470216094c1b5836108ba32bc75d865f0d7a19e459184230b76271402786fd153616446a08693094a27144f88a1b0dfa04a40ca8a9b02d60bf46544b238b762c8a75ec04f00a226f434989a29d7700947058da90106064c4de80511d5a268a6c2c5bb15f130d649b8eb115ce26c408582531b0a117c22d89b7014a013c6d4865f0d7a19bc37e80db150e0a0c61a4d85926e3ac457389b1021636124d8c1cf039a32fc4bf85bb132a00ac4d84ae79d6224dc2dd8ebb12ee265401489b188b6260c4d88ae6970b11244bf49b193622e1275dc5bb1d6224dc129802502163af422d8a469d633ac4759c5c5130d3ac60e781cd1d6e3ac2503cead140d3ac649b8e89000a361475d8a231d623aca75ec7871d77094c27884f51baa383c2dd8053009e2be45438765136d3ae60e681cf1d6f32fc2294eb384a6383c2dd804f1646118c4de4eb184a637d470785bb0d22013c02886651c16064c7568a1b08c6268a744c1110216261a6c2c02515cd34ce041805514652e16082810b12d925c627884648ce7029408086729267016c6c24311848e37d2002c1cd039e0c440028927128e32fc49d82471bea16ec65c895d0de2073c0e68cbf1276091c2a68d311d6500160028a2e815b116c564400584a608340e681c9039e32fc00289770a9a00a449986f10de632e43328205015a0b5c0c9819d034625c44b780491a6524ce0e781cd197e25dc2a685bb1a6217144ca898308b6261a002c005039e073465f85c508922f4a056ce8912650016085802504a609a46fa8e0f0d1a00140564933810e382c08889868adf01541f043119266094c18886610cca1b6c3798eb119b10c4649982530ade152c75b86db0de216ec66c8eab1a6217142ba8eb91d76260c57c8b01150e36a41888b85136d3aee75d8987162636a423189ba9d77116c22e89951b52271275ccabd1556116c5574eb780560f32499c56f124e250c0188eb7048e08ec49d893f12661ad4678892f05de2582499cd6f12ca15c43608ceb0b7617144ae894f0b16331c499866908b6252a75bceb70ae215d44b28d6f127d3ade018854b0b2a3ad65ca86f08adf152c128856f0b2a1bc437986db0cca3ad44938e0d80620f2a2b7c2510ade15cc75b86611c1a3ad4759c94b0b8a3aca75bc6db1d613ad601581a7010e382c0888e89130d38364ae8e0d13293ac62b9856f0a961714758895d12963ace22d894e9d6300ac1e54eaf8b3a3422175c4790249054e0e681c909ea054c17581509d5b07340e584b903113aae2b885949d4301541248ea09d5308f4750c1a7010935f60e681cf1af93a7e23885989d1f161c2cc4b2b85b22bf618088b8836b07341b08367039606240c881b506350be617c820295cf094c3c3420d841a290a562c051032a01fa3c2c0a5020202c2106c785041a3a3c49b49e994660fdc51f420d841a25ca4d8c11108be261a106cea10f0a083422a89b113d2170422f89c093d3042c1368023014a17044f48ad5009629a4122820313ef1a34056c66b015927a608583f90f5d26c622d85c115e5238620b846315e50be634886651c15083622a820d048a15446e986910cca3a843c2802308b60be470a8da900aa117c4db42f9936209142a88dd30d221994085802305f201541fc840300fe2384568804913d22cac0d0861d1565238631088e10342115c024861b13ed238630d8ac485f30d64136836b04fa0be430d8b0485f32bf40fd835906ce13d4577840f1592012417c89e109420b7c47049b1848a15446e986910cca1a34335810b04da008c0588005014a385403f860f0c2e18545958403034e2aac23189b0952f183c5734a6d8796340c041420d841a042c13680791d420d641b5827d152e3a4c3e985810b862f4c22b847f0aba1662106cea10f0a07340e7820d14da1d944d580a5049e042c13680231d3e198453ac651016120a653e860f14e908367508581021609b41ac836b04fa07340e787651ae220a465f820d1b9a0d041f889b10f5e2a9a414c5811ae20d641b5827d09e213d452d8d611ade27f453c862114ca130c255819d068e20a2753c03d14453a9622e8b129d4707340e581930342065452d89fd061e061a750c5b7148d3a7e085802309e213d474f80831c16015402881a71baa27f469c8a649d3f042c01184f109ea3a7c70e807f135601546ea845d08a93a7e0d081a70336274c53289fd009234e452f83f914c13a7602489d29d23073c0e58e909d1f00fc22b4a97839e0734536ccbf08ad264625b831c8f0b0d641b5827d1d322a5c1ac836b04fa07341b081cf08aa115c1e0802103ea0a646ae8e8d0f0a29b474f899094db09a41368a6c9d1b3a34144828515353a3627884f5135e0a1c65d4d5d839e072c23a80fa952f0d641b5827d1d320d841ac836b04fa3a3c74e8297152e07340e78e9f1aba) (ReplayFast.packedGroup 6 0x6664eb8119000a023403384a30aca084417381988947342c6aa85590b3214d42d3419993ae0464002806900ce045c22484f50aca0ee410884a3033218846aa4199800a01340ac84f109ea130442581f114760b5c0cc89b7159227844c180a5174906660cc89ce93af11240ac84f109ea027c04b843b087a109c03384c102a6127c425823b13da2bcc0cc8b1c909713d424f84f102b213045478a8713ae0666254819910952e662aa82df17313a4631082f49d13059432f4df584720a140cd82ff1c3a341c10d4ddd87f20f7a6e3cd171bc130ce08c8c329b3707340e781f500ea0082682c557006e34146724d858392073c068804508a135e61198082987b0b9c2504525851615e461e416583e219bc35e821d0436035c29281650c8d23861ff88e096272c4c6a78a8a9aeb08e45514a1f82d2179450f4d7398de0eba6aec4491591332603a8cc89aab28fc11d8a269a5307340e48d54997f08e41298a9294ff093c53f492b8032006c2c0892a987315646ff413b863208dc17f88ac801b003409d4a23833a12a467e420d800a25cc080810b134e018c49b4005841a1e2c224800493d300dc2ab8c391c491d264f4874907ee103457749e995922b542008ad08e933574579447f8a6214cc0104005997e00140f981f51d1611fa364c2850edd11fe0e48746800b1d241ac836b000a11fc01e8277004634a465f878b1d4e25cc517826906221a443648dc7147610ec45189e908b616ec5234749800a11fc01e8d29048e288a23fcd29000a07340e780210e920944123823b08fe025c2988d7288ff34a40e781cd00421d24298878b000a11fc11d824704a202746b9cd7d1446289c5158211067e35c26b6c9e9145d1d260e487489abb0fd458e4d29947e32fe3c58005041a0dac27883610ab210f42cc85810b0e161414c8e9108d932a61fe84091591325e01083c308cd2e1e511824314552af62168598956f13c427a898304d23752555ca930b762a6a53cc9c1050a2a4a525ca57050a26aa3c5c36b06b23ae413b820d0f1614cc29f85a68f17001422986c3839a073c1e0803f004119e61b58361039e072c07d84630531110e01e8e98815b0f644b84005815a110c4a7867915d61e2c74484f108ca119c002897f0eca2a2a002c0ad0cf2110c575894f000a1b0c106836b039a0d640e783f90e3e2b3465f8276938b2a0c4bfc2391ad91e2e0e681cf084632fc5914443815a07340e784430f163adc49d478b8cf202b4278846506b20dac0fd8277041a001405686790d861c7e2ac8c8c8887083400280ad0cf21b0c2ac836b039a0d640e7844307fe102c5648cbf04ee1c7c6468af88e3f13c46944443815a3a2400286790d8607340e7871f13061e2c11c8245049e25ec4bb897d197e110a3c5c055039a073c3c58977197e2c8c4bf885b8106198436d8d7507951e2e106855906d60d640fd82770b7a32344ca471f815a114c4e2878b07820d641b581fb04ee02b474481cd039e216c01081250e3d216e1ac836b03f609dc0e483d310b51e2e4e28025015a3a2400286790d8608341b581cd06b213c427a81cf149609dc6ea8055156e093c74987cf155607d46b08d6f0dae27f42648a790cce12b4040878b1d46008474e8452956f15646ee8ab6949702b475c44439b9a188422149c5815a001433c86c304d2271432f8ceb14963ae4555c4f109ea375452d8055155635846b789fd0dd229e2525c26904ca02b410680050cf21b0c2ac824f1496377475c8ab7991a29c2555cd1114ad292e13481cd039e3adc53049c584d209940568e89000a19e436189c500aa014c0288a8714c2282c74c8d61008e2aac4f0824f0342021a4e2c025015a3a2415c808292af29c455e8de713e11b0e4c68957161a2bcc74481cd039e1b0c75b8a688d8701541ff8025048a35d470a4679800a19e451f416b88161b0c0b5496583ea24aa4b0c96115a2102c5844961881e1054566495381da1f6a497c60b098519e6056867908a524ae2ac836709ea16742a286170c16173a493c0831a0e353a47dc0531b36353a361cc971bc119e62c28d728bcf046c3ea415b849e2ada056c005147e02b4106836b06b215640ad8277138a249c47d8b87129625742bb81cf039a32fc4a3803106d60d842cc83f1087219cc4a9892b0cf20a646b882fd0bce259430189688bcf16641f884a70bce258430b82ef12861b0c49748fb92ba073c0e68cbf06d60d842c385850b0635f449f8299008e0a1c47d861b12d123ee4b2894b09e213d44a984bf093e129c47d49c5949602b427889c50b0a11b24e2ca4b015a08342ac8b87138930d64bd8a9b150e19cc4d74b87884a1662525c35906d6056c13b80ad06c2292c1f88dcd05323572591c025005625fa525c45d039e07341ac836b02b609dc65f80ad145e28cc4b9802b00aa042c59186cf0dae1b6c3338083049e28ac30b8d6714952c8e523845d146615dc6bc4ae7945e0fe451949c589e211b24d8c57719fd1f3e122824f14b519e60e781cb08f203ea0adc20d0ab2169c29a8e9e815b08342ce80ad02b615642d34423805200944bb416b848a38920adc005147d02b60028a3f0b0208341ac836b04ee159474f4005841a00140b5815b0892116c2118411080a02b2211c94b07ee251a0adc16b000a07340e78423197e056c493893b129e09a401782471bea)))) (q (q (ReplayFast.packedGroup 6 0x37423eec4f5001e00140228041093e161400a815314860dac1b0896519920a745c487dc8fff003c0028041139d1e1e56689e517a6354c55747758b0a1bf6214855a8d7f161432cc4250ab518d603b83f10b0a156c521415b834618d45684077948601dc0ad8a3f082e104406b46358326065450345f783e6010c010415b947e01dc52185c502b600ac06b415b8c6a17140ad85f708b62a2c029815308b6118c4dd81051d361bf22fbc6350b8a056c0a986591d1a17dc02786bf0d9b041404146bf8cbe1af45c78aaa8cb3034c2fb46358b8a056c31a8659020a17da32cc46308b6191e08289ba8c6b01dc0ad83c31b3601042e2863513ca16ec22d89f08c6b054c0ad80770b8a290c31a86610db6196231ac5910106021c02781a30c6a118c2fbc5bb0bed18d60278ebd137517de27884f51d4a32ea2fac053144d059e0b38a4282b701dc52185f502b6059e015844f145d056e0a98a430392073c31a864702b603f422680d10cb2099413a86cb0bee2f4a0adc64702b6059a32cc3cd01ad191e0a981110c8e198469946478db6191c66f8a2e8c8f113c52146359486003c06086350db60f342e280d68c6b18d43678da7146518d60e781cb00aa014c0278a87136e0a5407d45f78cb21afa2fac0770bcf290c278844d08c9059e521844d15d5056e0a9878681af11342278acc80ef001403b806d01ae2aac0a9800500ee01b406b8a4302b625cc0b385e7004a16ec4ca45e7800a013410681530106197c35e8b8f050e054c2ba820d19fe2be20b3c005009a08344c68a931662009449340d780ee117c002807700da056c10680d702ce2bcc4c68a930bb700944bf416782a6056c03b80d7041a059c2b98cff004a3aca0b3c15b0b8a2baa06bc8e1161a1014575407782b6054c52180d700ee2bcc4db8983014a00944b48da90cc219445218565000a003c106820f04ca02c203bc005009a08340a98077080a15cc6f98573080a054c4b686cd0bb501de002804d041a054c521898d1382009449d80830cbe1af403b8a1500e22a4c06cc57f0de901de52189c1131a001449d867316621674106804d02a60094041865f0cde33ac05280d70aca056c00d807902b21ba403b8b370b1634240b382830b3a13c42d9846708e217dc2fa84750ffe03620f7c59d0c6a16ca0b3ca43127601340a980250106197c3378dc481af056c002804d041a054c521836b06c2072c685842312e6020c330865f197233ac4f083bf0bce0a0c14b822300e2035c534898d138228540f78e1504d20294325851d10fa059c1f040d7877e0834002804d02a6108c041865f0cde33ac2b983e113f226ac4bb89fd014a035c0b381690eea191a4fcc20d000a01340a985731486383c2e28deb170a261a4f0caf3156e1afc530497392e6101449dc93b07fe2c324b9caf312d3105c2088d5d15d524ee20283f908922b52495c9ab1af629c22f3c079041a054c2f38d0b041a01e408d82a70fa51f3e4dd8a0f130e2a2c2ed8025014a0a1474445db9b5225ca0adc00500de01d4106807902a6056c53c8e8d0bb601bc1f3845b023e1f6a2edce8d082e116c221ca8b050a26ea0adc361000a01bc1b58075052e083403c85e682a7290c0a98443197e176c189800500ea054c22185db0626001465f806d02b5176e129824514d1056e22184f108da16740a9836709ea32fc0ad8253048a2bcc4e08a6900aa04142b28313000a263400d800f004a02946848211041e0ba413285cf1b620a0c06d86710ca21e120adc25302b5054e0a984f10f9e0c4c00289370bb6160c495893b00ea01b42ad894388e2119a495c60b0bb7176c0a987cf062624dc0028071127624ac002807309e201ac23645db8bb6054c49b8587127618746ba45db8f9e0c4c002800f0ab208440a989370bb6187449583411aea0dac1b0806d053a089a2edc5590f9e0c4c002800f0422006c0a9893703e60dac1b0836709ea0c7449d806d044e0a742ce85450bb6173a49dc23914fd0c4e02183128f9f054c3e7893b02a6090c4b489428f9f09143e7861d14f925a630e8968925f36cc664484b809234a233dc0410239110e0a989368627159413a820e82a70c4c513806702a600142218b868627054c11b8a2a82a713c427a8153032606ec0d88313109607d46b786c3098624bc33d8d410e9227e45198a3b149e017c329467b83ea06c40dd81b7039a073c1f880931afa00846b883c305fa27e451989cf00be28ec254867a925f161c1a38d709097054c0d881bb09e213d44258d55125e377a425cd550626212c4f689e102a527b6089800493c3182c0d881bb03262e5c4fc8a27146628ec5178a4f00ba0fd4329484b862613c46aa8467087a30cc002431380c6019c0348d5509e227820a9c4f102a60c4c031806700d20194500823b13d90c4e0a981cd0396001401c809d1afa110c58e89f90312061c189884a963b3a2c66389fd048e2852221c275088527b650a89e1925611b2425c4f109ea10b421f84be8f17139428a415382a611fe0078039000906660e681cf08fd054e0cc89d702a5128e031851e82a72784251819902b213c427a809d012e1e2c08989ed1d1610b421f84c102a6212c11780dc93db073427881cf03ea325a4f0c4a30332275c04e86c303ea3a524ebc4f119c1128e0cc84f10aca083c13a84a28a6b13c4251cce10009) (q (ReplayFast.packedGroup 6 0x5842e4411582a601dc08a8005041a0d84033836b00c60a5c3ea852700d2290c53c85350fb517265008285134514d63a4844908860ff42098aee8a4f04540028a4301af30e403480d68947073c0e480d104ca054c2118646822b11fc08a809a8847155c2934115948611344eb40878aae00dc211407780ee045423f8069085635f41f7808709be0262043c153022a01dc034842b078611fc6cd81cf039a00840028a43089e113404384f1022611ac51f80c70e3d021e002847f0136044c517836106d60a5c3bd876f0812110a03bc023126e14d4521847f00ee021c002844f0b92128c0028153148613c423380ed0d7e18d22e4c1cb09e2073c23389ed01f5128e6548aeb07ee2b32043c4a300ef14d4043807714860dac1b08449089a00140338063052e172403189a68b93019c6b68d8b144d14d603b8a3e810f01dc0a984f107e2045421a843b08fe021c57985350b922a4c233865989e227b433184648b9314d40e781cb00c2373c4e089ed0b9203ea29ac06700c62a4c6e789c0810f196404385348d7f07240e786be810f023404380048a6b290c0e481cf0a6a1afe13a80d08cb314d41f88153010e18d2323cac91506373c4d946358392073c06882650bea152c29388908beb171456645e99592056c54145e789e213d46ea8a5702b701840ad4527806e3102043c4f1010d108e67882df1a85021e089846680ef008c03b843f126d01de52185591d1e290c2ac8dff1486054c1b584f106c20d9c27a829900ee045403180651d1a156c2c186210c760c6c264808683df2b3408489b282cf2f4c08489aa822b008c49b40f7806e155c672407794860014227802302a6113403b40d789e2018c2364087839621fc45b88b3143e22b203bc11506d60d8414c800500ee3a3401c81cd039e1dbc3b8802080ef252c4a7895d128e24fc1f98b8c8047290c03b802307e215646ff808712e2290c011808708922b9a056c44d0419021e31a80238046290c03b815306d607341b081cf015a035c04383c31b36109422e829708b63a343cb8021009a01cc226836106d60a5c74687950f320d9c10680830cc2197c35e866f01ee353c4bd89af14022a8c2f3861d063223ca07bc4f109ea265454d8cbb1c0a286a056c0ad010f021c51940ad815a008c0a98a430786366c2278167084619e407e85f5145e0f0c6cd81cf039a00840f981ef0056020c32f86bd1a9e118c07b44238786008c6cd842300a6013c4d7442386c20f0c0118d9b06d60a5c32381cf039a059c01080ad1486113c0a9842313661b24541442383e6290c22783c30046366c0a9802b0106198432f86db0d7a07bc6f083cb1496384a0b3c0ad00ee290c22783c30046366c0a9836b06c20134037829702ce0c4c2114167803216141e1855902cd108e32380f70b7a2b34589802b1d3503de53880f715b507be52b8a8301ef00a437a40ad82a6008c0438005041a02b4026801b15d6366c039806f0f9d02b60028019003608340118a4300ee156403c836b06c203dc05685851b3601bc14b811f0fde3a340b3c59d0b6607bc2a240ad810e01dc5218c39015903de2298005009a0834043807702a6290c20f8983004a020c32f86bd015a16042f4806d00d62a1c5058b0501ee359458040ad8b7a2be2043c07702a6290c1ec8055015a009401380d702ce00141068b23084625bc4c38d5f1bce26244be81a7010e197c6758d571336160c2de899501ee267a0b3c1670159035e224844d164502b65218527089a02b429383d9148601dc2ac815309e216742d3844d089e099413a80c70cb2119c33186bf02222a2c6e380d68d7f015468289c48cc7073c0e5829500da03ea323c1110c8d196602a8bd314be044442d464b8036344a293c00500ee0f6432c85270bd201ac036805502a60834041865f19d6015422f897f07ba114c50084a908662a3a2f4c4f11285179e0528e028a4f01540a9820d0106198c660865f19d61af43308005077e008c52180770ab20dac278836109ea179c14e85e90b0e01c467f851d0a4e15dc4ca8cbb14363854052892b0c960844094822705ae255c17e819b067519665218077187201540a9820d0106197c35e85590bce3a3c2f4c3d9186a3a3470b45e780aa0834041865f0d7a00140368a471a9e289a0f7c4f106c20d9c27a85e90c6e183c2e740f789e207bc07b84668b930a0c0ad40cd90fa068469f86908047003c00280230bce290c03b800f019a00120adc57f1b0104561b58361053200140e781cb12e2045407d4023801e001403b8a430b0a196435f86fd00a616140218041008a008c009800f002a290c2ac815312c2056c2e489d313ca044437ac0830cc21b6c6f045c9808a2584029802302a61724330865f0db61af46a783cb0086290c2ab80cd14e117260418da502222c22066c5590b3a03342d3415b92c2014c0a98a4313ba297c5668ad102b604446d288fb1bfa197c56d8adf0d7a16742a285c915c615f437a84631365196603b8585148619643ba4787834621123bac63500ee003c0028043008201140a9877502221e1c30e8b1a8eeb290c03b800f000a010c31a8a270eea011401181530ffe1f7449381a3010e198436d8cb910522a9c6f08a5a9053003c00280450086008c49d8a5f19e220a249dc15310fa378c54b8ade924f2b445328ab311c3155c70d487d8aae) (ReplayFast.packedGroup 6 0xf410849a38d021c2c4d383651345266e2f9817b13352a0e0bd85011a99268e1cc89a294ff012c5ee4a5f8022005c04b45dd8bba1512500ca0117dd281e021804105e107861cc81e092f7297c01e82f092cb25941a58a0712cb25944bd4a07940e29f61bd8d1494d3098c05d80a892f725ec53488e6912f058c0af889694f30f4424f4a718ac2169a534c2b71199299632e863294c307dc0fa829894bf0bc4513820e94b715942d345ad8b5a16bc2a2417d830205f401048a7858a0afc45349e593ca0a7252bcb5f16aa08d45a94a0f941e20c2525c83f00f62322523c48b09ed290e342867d0351286e2ef8a1a9477289c70082f0934f0e64340870b134d289e178856905e9287e039818c929f0b2c4a74a1b829e28520c3c06b030d285626b8c70941f01ec45a4a0792ca281a505c4f3093d27f64e089fd16ad281e50382a50556229a503c8b5056e2372500c23517c527962d78d71052d0b961c082e513c9273e1cf83b492ef162c2d94973939e324a4b2c2c712ee25cc1ce896493fb094c11c8c4492e725dc4b983a112d127e607a8b9a92e70b1c4b98977073e0e6c162888492ef25dc1638c6910d926ae1cc89ab1ce5137e26f84c493e30fdc5ba4977869625da4dbc399136d25de644897693db0b2c18c4977858e25dc47b82ab058e25dc466496d80ca25b24f2c27106dd27860f4806b18e525de1a5897693bb2514128895892ef0b1c1c083b112ee23da4ebc039013125de1c083b112ed274e5638b3b04aa25aa4cfc58f133d25c64b888f4939f1a1c3888630938b0e643f78169135525c64478915072b0e544b849c1938208fc11e8b5e93832f9412a8b54910b22d4464888511ae0e3c4b849bd87420ed24dbc25f052e322c06985a9136e07824ddc0671ae125c62d58971136f31b473949b3899618924d7c15f06110e1e1c3832f075d18ee2fc863a8e27140436441bf80c601ac0df465d8cba1c4a4d5cc6d03bd269e3188e2703bd25f60fc897c934739cc65681e0933f01b4665499b89be0c7c6648d86932b05cc6e4498d80c6026a4c5c16d1c9503d607a8d2a81e707341668c7a81df03cc077498980e2332a4c3c84f02d22042077c0ef0041260e09f8020922720fc4898161111d25f6166802092f70b0415d88a692ef0aac4664973919a0aac47b497181aa07824b7cd73192525b603184f492d30b1c4b2c2c511992586033822492bb053c0ec45ef8bde334232ec65d075d255e2388cd2929f0e941b7494b870638e24a3c0cf03b124fe1228e14927700cc6fe49378aea3402251c3f7094524ae21e8e8e8f0f103c3c348fb847223ea493c0531be923ce0298ea8916f100c75048b3848e383a271c3f709c522461cb8e5e82cf1c140b3487f8a923aaa06ec55501b905ae014816a90fb01546ee485b804e2b123d7c1010f5d07fe01981fe908b00bc6f04829806a0f2a115c05904551ffe0cb8d348fdf0e4c718465989f61962221c06908851f760308e168f9f01cc75647cd881e359a3ccc03519e106be0d78e6e8f2f019469242f780920bda3cac0731be11dd611d8c2c8dd3017c3744749873e30fa393c1c9190d1c261bf81d48c8f142432347058786366a37ec04b17b51b2603a8d408d7f012c697467987321a04385863103be178c0ac84c28cc7319c0eb80a7194118c61cc86308cb311cc2354647875203e40f6463598ee114a304c0c51d0117de4c5898909ed0036052802d001917d60b081de8bd314242f3c0eb18e517262ef8e528a6b0a6414e80a71c7d149e23984548a4b01246968e5689eb0eb46ed44a38a9634c40158eb488ff00a42a687088887109c61942738aca09cc107420d8db637e20f7c0670e0906d66ef85010aba32f426341678aba107c03a83d71a3e33320a9c065025606b40c64115839a073c2fb40ad80e612f405640dd85be081206bc073015b12e40da407785fe087a011c023126e02b403b808d80c627b203bc077148602341f8811500d203741e380d70e9103765218077011a045403484f101ba2b44224846681bb290c03b80ad011a0454033806500d203f406e844901a1037627884f500ee13041b0836b052e054c52180dd089e059c5758443141e12a44594167809a0fc40a98a4307f6104c4db8983150e2bcc0528c390a4a2be208ac47f039a13c40e78005089a113c28a80dd0786366c0108a37145e0d841b58297080e26f454782850f35037606e8aef15d6101c56440dd81ba2b441fd8acc81bb0fd41f98b0881a328bc51d83f514650236056807702a6290c0468005089a11fc0e684f1039e325c1b081f503061dbc5138285134d02361b584f106c213d40e58069011a019c032808b052e130445886090b9102b623f8153148607340e481cf022a0fc40568005089a034435f844f04ca059c0fa80210786196406e871c82cf11fc0e781c9015a001406882651486113c35f811507e2054c0e581671a4219e414185e7084617a20b3c0ad000a11fc52186bf022a0fc422781cf03920344132844d02a60dac0e68361052e03740b38a4b0e461c9c010416782a604541f88a4308fe02b4002844d089e073c0e480d104ca128c211842d0bea2b5206ec1ef0846059a056c11507e211fc03b8153148613c427a806900ce023c03180650982149c10680ad0d7e113c25180dc8a4f0d841b5829703961f543e087cd0fbe))) (q (ReplayFast.packedGroup 6 0x257c4a0836d06c60a6411d858c841f07cc314862b078615142c4836d06d213cc01e87e1041e0c1469e8d950266008405f80e2860b16ec59242219b2a06ec17a413f97ba10242068411078e0fc41b183690ad204fc4a88b1d162e00f4034809d1a7a36540dd8a1113ce264455887ff151904fe2b485650a960ef41b1836908ba04fc026807300ea01a449a894112aa256c4b1892d0aea116c4af859b051608844b3860d063212da110c1f10b8e0c14294869d044104fe2b283c7027e010c22b413f8a5611742b283ef12720f0c1b6835b03e6110c04e80a904fa008409f820a97bb1a8c5204bdb83e20b5c04e8193077a0db408b81191386263c054805900421f94093800d13dd1a8e0f9855f0d45163614388ac896f18a4313858d096d26466ac89910d912d0e22d8b42937b18ac31483c313792f2e2538cee974b363404245fb8c52189c2c783170bf52e3e1fb8798971317142e089510892256a5c3c951082625525c2c45b15b92dd61b6835b089609d6224827c81572a642c48b330156263c13a85b7165d02ae54c858916660db41ad80ab04fa11242de8b0e8d4718ac31483c30d452d56012810d01052cde31586270b660a0c0ad44b7896e17ea598c5e515862a8417f8a20963b2c74569840916152c8e55a840115592c762068413159d2c6e2b582f6962b16ec58a45f18be212fa589ca35080228f2586cb0d07fa10245654b0d95da0fdc5674b0996120fdc2008ad296132bc42068aca960b112459f4b019a222c0a54cc62b0c5207cc1e0856b0a890f8e1e1862b0c5207cc54c85450ada16241f18af98b762b72579c5bb16792a662b2856915e615d42e08a9895e717040ae8b3e95df15cc2ba8a8895d72bdc2248aec95cf2c842248b0a95c728a43ba89a895bf152c2a48ae0955f09ac67242ab80ce0aaa521c54b07ee34c2120ca57049a09045e5467b807619ea37bcd1f0d911b9627f839f03d1175e0af8c930656290a103c0330aaa081a291cbcf0952148c26885d70dee1b82355c06500761b92345c68b1bc51aa617f833b0d521aac35e85208d571aac35486f70d7a2aba56dc5230bad1a6611587850cd61a6234ac6951ac52b56135889c95a3018c04c4acd805235e2564c19d09521342562c0530472020a55bc57f1a1d2ace301860b17e52abe2eb85231b452aae13580f6954f263423648919b321b223f7c39b068a0ec2359c2c90fdd11de23b8cdc84b309643598890930701b46624469930611a223fc24d08fd22de01488b6931705044c540dd806603722e7c2d30b9d29861b580230b3e0d6413e453594c214d20b2c05702c9231e0ac88c6901f01ac407470d877a1c32551c0731ce92a6e0758122951f12e44e7417189360bc209fc13f02e127b61c585f493bb140426049cf80e60fba4dec5910a89260e5cf83ee92bb14ac1f748a183e622824a7c4a707b52456277846492270e0c4ae48f18396253a46cc9dd049e094c55c48a183ee09e2245c59f004505c62458170913715741eb483986e63a5a060c0c100410b362b28e2082e30b340b847e58076260c04e47e3836e06c422047e180d20aae01e809a80ef00f44c6405d80ba01da152c06b00da27b2151c2a30fc20aac15288a08fc3236445782b70fd90a261448285188d0a8e3f082a28fab03140eb42a585420a943ec42a385461f8c15a87d48fc30aec15782c111350a8e15182a90fa50aae15582a10fc905d607581748bbb17642ee4711818e11d422a45e7874a17a2283c38d071622621a1c0eb1a95063e1a1818f0a0e0bec1d085e7053e39140c589128bcf3a141a1c5e706fe061c3f087111c6a0d0a3f0c5e71cd2061c3f082b90fd51c4606181d9193a0d7c343c27704fa011c72445e79c8a26f44e788e30bce0bec48388c10c6e240444589151072324c3438711055a23c40768e651a39273e4de82b9118126f643d8e451016205431b88690592216419485e70fde21dc43c84d70a0212144de839d01da097c14b89e51ab201c426049bd90b20ab4431481590be1fc615c88588c6f0d1405045e7830e1f2a283c18706871f8415687f085f714241cf85e6830f25a41a183a1139e141c31b8187069e0d0c40a829f05f6244e5dd8897912e244a4c3c391151d033601580cc830f0d0c4b8837f137903ee07d8186912f225c4c3481592e220544b44a4b836207a2507c03d012d03ee00e801701f5273e742834292e30b1442c41bd844a258403881bc828b051454d49478bbe3902442c1690e010ed61c2894683bb057c0ee434386860b1446b434392ca0d0c16288c0868725a4453837d076a38d41a1834f139e2fcc4b8832911090ed61da8c69114d0ed64538e3510b2229c1be83b51c76283c431897116ca085c4b08bea876b229c1be839f076a0d1442c8a0f16ca25845518bea941f283c52585ab042e308c7278bea9547218c10b886893470e8c4d146798a0219e254dc0cb03a506160c28646951f1a1435289ae922b0e441cc8914902b0dfc40a49af85920cac4d745cd991a1674547430986560c2216ac5cd09160b5254bc2d106352a4e16482e294cb0e3453245cf891a173a547c52b0b651fbe0b187008cab0b3c18e463b877e19521d3c3a70c751a8e2c285448cab018432a87dc83bb0e443518681060e077410a80d3052d1c061c985e50e021fba545c223052d2a1e2af8210934f) (q (ReplayFast.packedGroup 6 0x6f4044860515ca082c2518966854701dc0de8089001a295428988d30c0a082e1288ac284130224104820b14990a262b9887c84170224105427580aa009c0d0808484171804528420996522c9c2fe8b2c837b0224528860d011206f459441f19a2e1e620dec607165906de01e82e7036e297c0aa40898af600340de81f1041209d45698add0c22187c56f8aa901121d94128820a84eb07c413a861f147909d610481f1037a0d6c1b18627149209d4289822187621912104c47103e206f42f1801d07b20034277836306d213cc56b8b1f1666187c55c82210412285c264831d0605088655c857b0bc60d8c1b489590056088454a827d863608f4673422184422562105c5950dde33ac1054089950a022455442758a96003455a825114861bbc675808915221d94105408980c20222110c765138623646fb420b801a1ba46d3805500b626fc49689a5041300f421d8d3c83e306f400e8b3b168a2ba40f885c1168107c62a5800d0c560c4c52d89a104ca00c41e586c50cd61e1422f89ca837b16ec03b413f808e379203bca41003b01dc23c80770872007409f855f0c5618a40f985970a8a005454384ef07b213cc2f184bf0412129c2568a13041606f41a581f11569082e11c824f1522358455a42098efe0b1439841f186b60d8c1d88208827f01dc21c801d0abe0034315862906b60d8c0f985970a8a192c00a8a87027e2b94301860b07660824554413f85ae0d6c1b1802b027e180c2ff860b076607c465581bd041208e454041f183e2082612781bc83e32b0455a8a050aa6067429141bd8e3a0b1c3bc413f85ae0154594813f1ae20bf41a08ac3049e069c19d86ad010904fe1b68363154208e438e8b3705660a643b8413b91aa16ac45840778abe37fc524836d0276157c6ff8363199e161c14c801d001a28a41438983116208e4514401d8abe003400e8313027e10f46ff8077022e29244d4867312e901de09f843d00ee04ea09fc4710abe00341b683631bfe37344af894105320a1c4588237128a18744b5401d827e00744ad413f8abe0f64277843d1c4637fc06a807708d904ee27783d90abe37fc23640d586da0d6c09d401d9292153c00e80d512ce180c4b540d58abe0f64006862b0c5213bc27981f30bc625ac30d849d12aa12fc253891d0f6a165c2a2401d9292003417786151262255430b85ff128a259c2538c94801b00740de8a7f07e237bc006813f01aa357c51a8939080628f20dec00d027e28d449c83f9146106e6229831308a103561ad836909e6177c74884a0803b290409f800d146a101449c401b99f625442028aec801b04fc1f8836d06b600f4006801b150e082c53f82111b3e159400e8af515fe2c3458480d5013e04ee08c827c81ab019c5778065141a2a2403189b909de0d8c1b48193011606ec0dc8aad01aa278a00ec01b14fe00f4543800d00c60194033813f07e200742c68119013e28c41b1836d052e0fdc1fa89c3152a2c7c14281bb0275035616e80d48037003403184ef027e006c233401d961a007200dc13f07e20db41ad81bd013e046451a801b07ee28c413a86fc803704fc0068063003613bc315862903e607c452041bd801a018c277801b027e18ac31481f3037a082457a81f18abe07c42a24209801a019409f8a0d00ce2a2403189b90116064c16b84ef06c60da457780d5155a06ec10440d583da0c9411f82ff06321f5c44080d519ad06f6006819305ae019403381bd08020fdc144832506920a8c1ad836914260884504434986b60da45488a85044306e411042a385fe08fc34a428986b60da410481bb03722aa4110cd4705e9082609f83f109e62c245918def077230f20dec00d00c613bc09f81bd148207c62c0846c8277285c54a836306d204ec55c41bd86c60db4006806300ce0a5c045801b0c5618a40f9854504120d24151400d807a04fc1f8800d078214c429c8211037a2c242cc8b1f15ea0fd456b41bd87e202741ad83690442185452081bd07ee28d20dec3c11461007656b83f3161d00361f8803d013602741b6835b06d20034093801d0b7212dc53f401d86da0fc401e809b001a049c00e809d027e0d6c1b481f307da36540dd81bd017e28ec10541bd807a0fc41b6809b001a114c093cc33022e02a2006c03d07e202740c9809b027e18ac1b6862906b613bc1b1836909e607cc01081270aea16e461981170b1a0b5c3f28133036205bc4bd8a2713ca09f42a281bd08922c240068af1163e17dc56989bf156a2a442c082890062029411b81f10c7500362e38a89130a26e456589e303e201641de800c8b8f0fd44c089b5150a277c554802d014a07c414282370c7516e61f8803d013a04fc27983ed14fe17246f7459b88260fec57a449795e22c7c1fe8ae687db0fb424b8af107e62c2a24bc40707ea2bb21f6cacb159e0fec569413f87e2125c1f687e108ea04fa2c6c36d06b6082c108856504f915d669e8d95026504fe09f8a3117ba2a642c485c5162912de6a38220892f04fc351849715ae02ae35180ab0df9125e09f83f1082e10641ad8369096e29fc54c8def0b1216ec5928b1b092e0bd430f8b44896f2b3c22d8af887db04fc4a48a990b12257c35189590b722544107cb750df904fe1e1862b0c5207cc09f854507da07cc314862b078604fc2a2858917ba103420883f1041e110e2dd895e878f) (ReplayFast.packedGroup 6 0xd0639a89650f450cee31384fd18fd0c8e2898a530a26143452a8c7e861b0f045ff430b861a0c2a17ac0671b110ba60278107082e020a173c0510052066c124808484fb1e6416e86ea843f087c5d884ab1809087e25484a71771083e06386fc837306e41078c0b08023002107c41307f6300a104c24704862fba0dcc1b91811070e68b8df88373171460940ab80960024382841c8013002451c820f000d00262e28009000e02ac21b8a40815700245ee800714fe012c6f781b908de13bc0e1814b0155070e1ad83690bbe0bd20dcc46f000e37bc0048bdd0ad6012c27784f3077204fc25081bb015733d404e400d92ce0c041e340098012001c54c85c501562bd42c085bd15f500261ec846f0c56001c1e086290ad600240038a99001a2e242de89590b02257a006c5c3001a04442e285bd04122cf454e81b90626176c0e14209800e2a640068581165e2a5418985db131d070e5c68996837308e454e4007800e11bc0dc41b789de33d206ac069085631f404e8d3d03760c7203bc1bb0139001e0038a3900ee167c0db821f01aa2bd42db820881ab157c351894d087a388c6ff80d503862bea10fc1b71472001c10f8af504fa1874583427d800e11c4556855f001a18ac31481f304fa1514127877c84fb2ab41b183690b06161c581827d1511087e3518a41036f06dc10f8a38850f0194621421f800e28d4104c45b1491070e01e85a909de2a9a0dbca390b6a01de003807715962bdc1898985006206dc57a81c30b762bea0e1c1c3129a0b341328313130a00c40db8af50a9600341e686c50db619ac378878513721d94544823b1c0d070e1898985006206dc57a8565001a18a4129810b0b762bec0e18a89079a340c56241c39d5e11c43be41b7862626142b2800d0c56296c13281b7129a070c54484711b99070e085823900a62b14330865f0ca21af43c28d4f1372117c57d41b7801a0db41b18627087a24ac6ff8a8915f60a6409d8237160e18745564077801a18ac31481f307861a8c03b8ad7165e0c4c2b2898f137a15140188a950ada16245998287036e256401e8069084e1f845ed8210836f08e408580531bb22b1203bc45b06da0d8c0db8077037b08ec51441b7801a07cc0db8af30aca26f41f141b78dde1af40f985bb167a15944de8a9d0eea11744e3408986da0d8c03bccaf1991007602d8da6800f001c0dc40099a122452003c00d0112001c03b857300120bbc5188cd91b6a1bbc6758669139a00744fa8cab1a22276200ec5731795002603b8573000e022400e83d9001a2b7c0de85950dde1af4675866914122b8426584f3093a00341ad8369119e111c01e81b713be070c0048aa883870db41b18289177e045c57141bd80ee001c0068573196a138a004c2f505ba22fa003c089099600741ec800d0c52001c223800915ae256402a81bd0ad20bbc50589ef0bc21e1c0d182e90386194c55c8b39047a32ac54a41bd803a002456b800712b200ac044800d166a1f3436086c70d9633ac65986671aee2b2459c8a1719562a544798ab90c0e2cea004c01d0112132c003862911b200242b482ef05d2282c2f04009803a022400384cb07b2111c006862909e61274004856504a608ec3d689411d5e110a004c0070b82094c4ad4007803a002417783b9148206f4003825113b506f600e80090772087c5204007801a00740448009077229042b986b50d8233ac00381bd0bfa2b1a0decbcb1585001e006801d011200f40048d9f05ae290435a86c119d61b1c33b81a51b1e001c6d34009803a002452041b780ca00f41ad81ad141e335408c81d68013022426584f3093a00f4006836d06c615cc56f800915c206dc3348a1d037a0a2411d8a9e837b00240de41b7801a1b3c36d882913e606dc0dec251158106de09f82e7036e159406a8e28801300240de82090646181c11d8aa48647022400685730476067c540420980120824181ca29047e28b2104c2090476280a104c03d00ca06c45df8479013906f600481bd09de0f6404484cb09e612fc24e803d003a00344d9833b094e2474311820914120c0c5df4209894e003410486e10dbe1b6c6758cf10002355a104c4ef07b2132c27984bf0646082219dc23b1541082601e84cb001a247410484d0864701340318065134a24dc50141bd89de0f6404484cb09e612fc2b9849d007a0074006836306d207cc0ac84a906462f3c3da833b1222057c00b89f9112900260448573099613cc24e801d00ce06f4004833b895213bc1ec84cb09e612fc01e800d179e247431282098676188a004c4ef07b2022426584f3093a2b7c0de84bf00ce00f400e800d06da0d8c104828914422824253891d0c46002419dc1930606025a004c4a70012194a181c03d0c4e120c08c864506961632144c067177e0c3c08b820b93ca2582104c089099606f400e8624837b15cc044800d1b8232ac0de8669041106f6044800d0da632cc0de820a843f0944554420b99563704104c251140906f625484ce833f067c5e74089801a02240de820900ee082c5698ab504a22ad459485490ae6057437886ef0db61af46758b8f051227ac4aa821f152232ac6d08a12843f0184326821f156e284c151c2fd094a054a105c20b054610ec0de801d13a6082403b85490ae600342ca86ef19d60c0c02a8da686070a8c105843b12d5082e151843b00ee))))) (q (q (q (ReplayFast.packedGroup 6 0x25545338a9105320a9429c405d80120c0c49c8a29144a069c23f82a50a9a28d452884bd00b904ce105809f14aa0d6c1b18303093a06dc09988a3057a0ec44654133807e0d8c1b4855106320c0c1ad84ef0c4e13cc0998321098201a404d856907623374322432186422c4a099c5930c4a13cc27784c3007e06dc2c980090c560d6c1b4849b14e20bc4099853b164615d4288844b0906109c61d45758c4e227c45488a5113a1794093453b80d20fbc04d853b08ea030422a449d813e29541058551060612742fe81b10c4e23541b183690632231427784f309862cc4468449d813e082c18184f3093a233c10581b196122c7422d81b08ae3026c2b4c3b108f619122a8c00906060d6c1b484f30d560bc42b4849f0aa204ec45f45518d5613cc2b4849f00120da41ad82f10c5217842b085510072115a2a8c35b00ca13bc1b186270aa115a6032835b09de0d8c313803f0aa3026c1d88e4d0c8914e62fe8b2880bb28a402e89fa8a472c842098b10837706ec2984305956a0b6c59341bb837628b216ecaff05b62ab2118c36906c60c6c55a8a9104622ca2165c967001224f44a2836306d2250418d823184622bf214cc00906d20d6c1798ab5164e0924165420b9482295404f836306b60ec42778627041639dc322420b8c3629520ddc2db149904ee004813b14ba29dc16e89d4827733dc16d82df13b5049e0048a7b05b227d206ac8451a062d5204fc575024e035452a861f013e10640dd845b0609027e52a86130ad2187c303809f024e06f406a85510de6199409d845b041504ee004836d06c6189c14c88b1027628a453982b30947014c566412781aa148c093845b0a7106c62dd85c1164a2cf4206844915b9049e06a8a55024e187c584846f089206c4144c5c115ed06c620085c115ce2c22093c09f01aa29540de86130c0e187c2b485510dde33ac0938b011541049e27984ef097e06f409384f309de12fc00485510de21bbc65c86bd0512298c54483110eea35144c289b9141a046401c806303620262144cdad09d62a42093c127129a36b44aa420b801228945288a35147a15346bb8d511d55027e52a861f14aa035404f81270c0e022449c81bb09de13cc25f88d1147a28d402a80090946129c53d8ae51166112c4ce41bb8832101430f8af0824f002412382531279027e303800905ea049c105809f037628945288a3d13a228c412385711b69082e3138117041611ec423420b80ce0db41b1820a824f001c17a806703ea0db41b1836909e600fc2188289024e11022bac523148115a6004854d0a9229da2a8ce070b2a15c4550453d970e105c20c8b0a8a7329242dd8a408a4b091c1178a94884f120c135859b16410356291842701a9120e2418b10884f109c29285390b822c4229cc5c50a4b109c58785c3165d144600485250a2229ba292c26b04d2264a213c1b70c56158c2d341b780120db41ad8277089e109a06ac5231482114452a80090b8a2f4c1238b15159e00245e9862b01aa254420881b704ca29c458b8df90db61bc443f8607163106de208800908462f4a06ac45306c6149406a8533030632342318265161a108a06ac1b706da13bc1b1836909e600e429285391a460a5c2c886c91b821b646b880d5098514e6003803906d213cc08980a70fc60262292c6270a4a17320dbc069036d14c60048a248a4b00e431584ef06c6189c2d9858908ce031c031809914963482291c61d14a9144613689788a1b04141358d0485970b6c45e42a586c60da42f1831b19cd074e00384fb01e2074c1b1835b03d21c9c63a8c6683a7001c23981c909f613dc0e980cb01ea04b60968c8106a6319a0e9c1c908aa114c29281d285270cd41f140f3800e0e8c12f82cb052603cc0e78a61140e00841528a8a8183001c05b80c0817b001c05e8d9689e3001c33d802109c702cc0a844cf800e15947574115800e045400240039266000c67f4015802234da003c00700290cfe19f8d9089930dc419a83ae819b092406644b7873a322a145cbe918420a2c5c940c3818609da255cc29048628021cbc61b184d09661cb8258890700241358bd2884f0db4213447d87fa105c5b7437b89ce0cea19ec37b0679111e31e85188887008c2e08a3e8877031c6584427801209e220ec00906da0d6c13c43ed86fe0ec21f1c9ed18de3a5a1e2c16917750f062028b7086830cbc5d7421380122f8200ac0150eba0f040628e82802b0f8c3c8834105ae005429882130a7a169c2d083c517b10f8e634875c879b11d409243c583fa1e0a19ec33d0da10e1e1b9838687870e7467c43238aa22aba0dcc645182d03463738bf0800f03440dc8473000e0c8a1d9c4e5067711cc66e4007800e0f0c51a83b319b9001e068833b0a7a14e41e183c1078a13ec27b8007144a245423385b3052a28a41178b36864703440dc83c514aa0c3627d84f6837307243a8847d09e21e2a068c3c307820c341e681b901a228cc1f98322879b0f0c51a83f707c629020dcc3cd078a0fb40dc850f09ed06e61e183e303710fb61e2851109ed0f3618683c3180e0f341fa8323182d0c3618683c3078228c45ff8bf5145e0fec1d98bf887c70fc429c85310b310f361e183c117fe0fcc60343c7882227c2191c323146e28e41d98c10861b0f1c18683c10a2228c45178c7e878f0f045fb43b38a1e31fa1a4c37b076d) (ReplayFast.packedGroup 6 0x103627e844687b713ec239851883af0dfc0eb83db18cd100628481bb98e627840dd43db8dca029c3a443d387ca27721b4c25f06d10db612f8c9f06d30a5c64184cf04ed024e20580d4811f024c047802082f717cc0bd84de860b08e46a743038056102c0298a6c860309b405840a7814e010400342dd98e60d4c0eb42d9809e1b32165c7751a0e3872152c59d0b12049a14ccc0f1726041c5b1428987a6032c22941d388e634640e484fb09ca1374273800103a613dc61f8467173604c41d28a1e84630e64340870b03c218cc06985a90cb105de0b781770181001e0038c74845b001c4be4221800e17720bec00702f9082e0038994840b001c2d640f5800e03d2077c00701dd06ee0038662834b001c29a417f800e05fa0a4c007029105c60038ca082bb001c6b440bf800e02fa09dc007101d04ce0038d08824f001c2a24021800e008204fc11713190226034842107de347c263404d8a922b6c0ae401b820e33fa006c047186d00060008a550c0a049c044809f04160134181800100120d6c1b18369063604cc514800d00c6365417889d1144a28b45958a50801b006c231800d082e2c52006c36906c60c6c0068944826729540008513013e0d8c1ad86270441049e04f820b009a0c0c0008a5506da0d8c1b486050c220c6c14b8a29145a00241b4835b05e6049c45682851351049e004830114f62d1c4e482db050a22aa044c09f04160134181800114aa28a451682a50c0a294202ec0071b7a00fc220404d8002295404f820b009a164c1ad83630c4e0ec402e88d90c8a000452a820b0a26138400d88ce80bb0d8c04f835b0762000452a80670c4e191428984e7013a00fc01c8452809b0da41b18591151e2642000c001046204cc044805d0416164c04f8a55009a1894448835b09de0d8c313813b0eca119c46c8067024d04ee277846d08ca01b44cf80ed08622362026c00703ea164c315862906b613bc1b186270ace126c4de8d090a8a15b4026807108ca2364093c03f0ae1013600484ef09e601341258dd5033e27fa026caad140a2f544ed4001813e04cc02e81f5000226f42b3800906d20d6c1798089117a07d44de85670375000600382310266022402e81f50416164c04f80090c5618a427784f3000237542b9812702e206942c785450dda151c09d8d3100921bbc67586690ade0f844ff893d009a016c1168317025606b44d680ef19490696279800909de37540938a5d0c4a126c4ea81a50e7e13420b8c05d04620004279800909de3754093809f041604cc044859306b60da410285e3097e24140b88624840b001c02e8231000213cc00484ef1baa049c105808903ea18ac3148a7b0b1e15142a383da824f002425284a7095229ec2fd89fe8003027c099808900120d6c1b4800109360bc445e80070416153404f805d011218a431581f5026600042b385450936163c1188127129e2ab416c89e2824f049c5614001800e082c04f805d026607d42c9862b0c5200042b185450b1e1892000c09f0416153402e82310112164c1448abb15ee2cfc2b98d3105b61bc43778cb919d618941028669000228641f084a50bf50a26004836906b6027c179820b0a9a0174118813301120a2416e813b0ae634c402486f10dde1bcc65c8ceb0cca080c3348a2d000e07d416d88b7133228744b18071025606b401084e301310a26004836906b6027c1798089117908c609980890416027c004835b06d2299c55a854d04960a245788d310de232e466d89eb093608c2144c20b0012299c04f8ab5049604cc044805d03ea0d6c1b489bd0ace08c61798305117904ce044820b013e04cc56982310b762c9422d85c5161508c60048a67156a092c2a6823115e104ce044820b013e04cc298854d05122aa4565824b0ae634c437886ef0de632e4675866519b619a445b89df14121aac4a44289945a28d4125854d046334c437886db172104ce09985308363042406d413380ba082c04f862b0c4e04cc0d885bb12ee2afa0d8c36d06c632bc2e28ab08267001c02e86c90b2202240fa820b0b26027c315824b1ab217cc31285dd119d022610581b1013e082c02e823102661744004836906b60bcc0fa808914ce092c1828289137a158c59081b715a90a262c985c1092d0226200841301122bb42248288811307d44de85630112170459e845b0a4502260fa89bd0ac616d4044852284632ad4591841301122ac2099c1f502661004209840d046216d414c82cb137a2bac58442cb8ace158456c4299962e2c145704231881a104c20081f5046226f414c856716862c5a14ccb85163908c6003862b0c522c2457f8afb0ace3422099c1f5164e04cc58e8b09137a116c2b08b250b6a2c82099c00703ea164c31586290ace26f468484970b6a2c9202ec20b013e00241b6835b06d20c0c099805d0a7a0a641658231090624f44aa8963081a252424d844908960bc4498895b125209fc213448380120db41ad84ef06d213cc20c841114ce2c9c569849b0892112c17889eb164209fc2fb842785b20c86137889c85972ad420c89448533250420c8a90846300241b4835b0ba20bcc1818363046224f44aa82db08020b2c4a684bd063224d417f88b8846300241b4835b0ba20bcc1818419080a299c5788029060a378c1188689097a1af43268a1280bb082c04f800902660c0c52a8a2d00ba)) (q (ReplayFast.packedGroup 6 0x30846a7869719720c8c2268c1e81a3155c117809984d20404052837680c3002c602802900c22ff408b8c1b0b0a070c207840b182a303c349845d17722e4c068810501322e0a0e1c06117fa155c01480530016301411783c3170603445c9845d181e044418140d1820a034208bc00b180a16ec2e2809b18410186029800b180a08bc0308c1b022e353c3ba8c2108c62e4a08bc0290d2e32e418883231706113c60f40618052014c1178061022e2e4c14282d90cc2197c65c86bd0646087460f851d089e374c5c141178016301422e8463181e0c1461040618016301420f855d0b0a014c1178061172611742318c0f1842044420a8d4f182a1a6c17b8a8f0cca2eac42d8bb880c3045c60a841500c2303a08bc00b180a107c2c28029151e2ee4493862117e103460058c05045e155c0688323022e307a0b2c6211829045e2268303181d034602986890d221af43328d4f05b23084205809b88b6303a04cc037050a08bc71280a502ca1a22030c00b180a11745c9822f08962e0c030845b184101862bc8bc08017026c06883f100162d8c01483ff07f2100c6078bfd182a112c2ae8d5f17062eac085862116c62fc40d08dff11f63082005c0d1013615fc030822f00162ff401b83f307ea303c60a811717da2fc404c8697197203766f180b18c2a309204ccd4f0456308422f8b92801703441f8809b0afe08bc01f809901fa045c60783fb182a351c6af8c25175600cc06e86890d1a1af4335822b1726044c0318b8304d202c40058d491731026604d80d107e200fc1178099181e0fec60a8ce317da351c6af8bb917e230945d580330252065c5cc40998afe018411781fb0892112c60f8b830132080c01786990d122e4c35e8d4f0233117c61040d1813615fc030822f03f6070c5b18119181e045c21e80d117fa11242258c1f04f62e0c04c82030fce1a2435e82b30439034604d81c316c60464607843d022e0f6411780d105460a045f841c380520db460781c31706042c4bf436d805204444bf41c38896070c5fe409b98360db460d857f045e0fc420283fd07ee2d8c6078bfd022e0dc401f809b0622018c3448b930d7a08aa1b8cc1b17060db41fb844b17f90db62a6822f0c91046608c85c5183504661178dcf1726018c08c8b8309d6044c3608df9172e2ff208cc22f171a30844f48bfd086e326c01783231872307a08bc57f045e046408b8b83172609a4017869885470a8c6a98baa854715fc030820d0d2e1b3c6d582a3156d0346602822f01a22fb460a84c5043e2342068cbb9045e0342182c1110946341c18240d581aa03345c180a717550b4624384f6852f0f5c111c49109ed06362078d9c83070044007818c826700f46db40b98746060c12f8297044604cc06380b910b212040904133883a18ac1d18c9f04be0a5c31485a502650a4e1d18355059e0b4405f836c801b0dc41494009801200321e7c035079d0f1e20483c6892f0cac359448b801237b223bc0091bad11960048c36860b014c182428780760a1a16fc43f1b7d00761fe801c840f0b7c1034443801235fa211c55f134d0f4e10a88c685cb002417243c3805e24fa1dbc24911c10a7e1a68946853b0e444d741f788ea347c28f81cf039a0fac060802107aa114a0dec475173d056e24284d507a505564d186b681871adc264407d874218fc14f4019876e01f4061837d03ee07cc13b80cf06fa1d3400c82b30e2d030e03e83b702aa030c158829d0e45055603e8793055a1dda03ec3b703ea07dc0f9815500fa056c063827706a6396a0adc72d058a1dda03ec283076e07d40fb81f3096e01f41be83c3083a000413b83f1089e118c0de81f503e6110c0ad8a5908462a12221ca6308462b2a0aac3b70886030e0f981f701860552221c2c3058e1c6a061c38501850ede009878905861db21bbc02f13ee3392179cc2b08cd01f61ce807c853b0b1c159879284db136c23b4259868e266a120c5ab135506f61ce8e35191201f430e81bc846717542e9852883f3139c71e415585861d1a04cc26d04d62e02009c0130696028404c8353002607e40f9834b05e60e740fa860f09560904153876e8027004c04c839d07360e843c687bd0f4a1e6c3cf82c906ee096204cc09906b60edc11980990a7e14cc30e85a702a908ce04c835b076106f60fa81f3037a1494535415583ea07cc5228ce9144a09ac3b640998132168411981f703f20a741b78155076d0a761bf874a84670ec41bf82330e9509060fa81f308c908ce2d0809882ab187422140998046321404c81550a7e14cc0fa822f0b4e2f9a0aac1f30a7e14cc2d38bd881330dfc3a3407d83ee07e41be88a109160dba00fc4fb1c5d004e0098643048100660fb81f3018e09da009c01f0032004a00fc7530032398438b40138026007c1bd833b09c2055473e872e8033090407e837b03ea004c00c801f03e60cec27084e50c36055404c82330eee1dcc3bd873d066a01f414e4241848213ec71b81c906f6004c00f85431c5a05542478c6706b613da120c4830ea508ce1208a5717ca08cc5eb448389f638b21b4c4f91c990c262738bb481931794064429d969618645ab40c985920c2205cc3a304be0a740e4838506de0b3c168836901720324010446d81de352a232c4ab0ed9111e28083e5128511066b981de886313fc2d8442789ba399a209c0eb1735) (q (ReplayFast.packedGroup 6 0x2ee40058bdf1bce2fc411b83d2804f34c4602402580362d8c5278a51036a10840178c1a8037293c52880271836006c5ef802917720094602807300fd009600180271836006c5ef8de717e2293c0248029177211dc5f4823d0256357c60a81a703e62944201804d172601ac05380071706028c0128e0b19fa198432f84a50ca21af46b182fd0322078c6968def085e303c08680ae809b006c5ef80271836293c001804900522ee423b8be91abe30542018de717e208f40d380d9020a384434d40298006009c60d8d5f182a006c5ef8de717e2069c03c8159038a00a4262821f049e2072014c003004e306c6af801b17be379c03c8159038a30545f881a70092293c528841f00fe059c24d801717d2309411e86a905ae1afc63481508037000c02480271836294400d8c0502ce02aa00dc2450006009c60d8d5f182a100c02a83d90052006c5dc821f033a2e9200dc00b17d207d400180271836357c60a8055005201e4024812b1ac201c45f88021116e013405186610cbe30943288cb90cde126c2178c0f01322e4c14c801b01b614741538ce4813307d40538b83021e37a2026c555005222dc16d82491bf500765ef83130039009e129804d180a15cc01783f1004e2e0c012810b19fd01be0538b82809b0594017c0030092126c612854900de02640178b6301a22f7c0148de319721bc40268e57183e16d461081191a6216fc04d4119880a105c04dc09b180901360688bdf0132000c24d8c2500de00bc5b180291bc632e4378868f0df20b6c24c804d08323052068c0030936026419285931bde1264312402f81a2000c0248067005e2f7c2b58def0422052c04e402f82323054068809900de000c24d8c250a92293c5288133005e32e437887030dee3012017c0030936309416d8de3040200bc5c1844f036104ce00180491cae007208cc0d11b7e000a068cbe90006034424c8def0203002c5ef40d181320c942c980030936189204cc00317e2034404c8bde81a32fc40058be901a22d8c08c81010c3e309a080c06f0006012460a810117721b640d78cc700e20c3c2958cc307ae141424a85f08233064c23f83471ab23012080c419033a206a068c00305ea02ae0058be880df000c0378bf101322f7c126823516c60bd45f440998ad604fa037c00300920954125823f16c62f7c5f481330ad637bc0a58210806734445f4400380062e4c0198c1b0b8a303c2dd81188097007422481c28007000c60f8033005b170460d400380062f7c0198c1b048e153422780991705009e227801d8b82307a001c03318362eac001802d004e2e0c5b1804b17d21dd434d86b100de301400e844b181d012e2b5804b149e019c1898213183e162c04f40038ad6012c0698a4f00062d8c06880670156084c602858b184204041f8867317060c4c084c5b7183d0406155820f1cd503460018b630066306c5f487750d2e1a6c32886b100de301400e8c0f0892112c60f8b8302020294180406f8066306c2b58a4f14a202242c480d0800715ac025803318362eac5278a51020a094c03781a1032a068c5f88bb9182a000c5f487750d3619941748ac5181e0fc4202829708b23012001c30f0db201c41128d71180a0a0c2b68405000501be0378109180a059620d81c2821301bc1f882531c3a197c675804f1b4d01be1298e1d0cbe33ac1658be9149e29446f786f7180a170400e8c1f0892303a019cbab149e29440198b9300de30140da8b63004e04140848be9001608e45ef804b00fe01cc5dc81950252216c33086751b5e2a1a084ca51149e06d45b18105009e01d40b3807f008a2f7c5c18269014a24bc052802714ea19c2037c06f181e10bc2ae8449183e37fc04fc5b7184101be0198b9300b615745d5810900de37fc1ec8a4f07e210dc2198b63182a009c4bf81a317d20204330865f197233ac1ef83dd0a3a087c0388d6109162fc45ef82431b7501be019846f1205006e1ff801a80672eac019806b00c601bc0368bb916c630145f480270472288c02c4033806601661cb8c1480672944527803317be01fc02c8c0480ff107c6668d1f1bdd01660198bdf00b22d8c527848b17d208e45d581a3004e014c2018d5a80b3293c2458be9009629440da8437013a108c04f8c05181e0fec1a68a51149e06d460284370aba2fc411b8b8d1bfe3082019cbab00162fa40b28c0f089611742178b83180a016460a803316c600fc04f403384d200cc122810b0346015449d807f184a198465c81ff0c2e2fc202cc03300b105965d5800b17d200cc0b28c1500b307bc5b1824503de2d8c2c38d710c2a188417e8c2517e20164371416580162fa40b281fb04062eb45b14203848a044420a87da83f72eac01983f1086e107c5b18c05048a04444d88765184105960768982822f05945f8406189d6301202cc1a7034230546af8baa8017293c528800b180a01845b1805917fa06d408b8c1a8387171460741b184d6307a07bc45b01a316ec610405980b20344607405980b22e4c0058c050b7a118c61040d180b22e4c005845d180901660308b6301a22e0c01c8059050a00dc0058c0500d208bc0e18c0f0b8a306c0fd820301ee1a2433781b10146170c60f8c270032156430782a50b9e0082101c26504d61c7c60f41fb801630140308b63085a01a42c280d308d1070e0688b8300b2002c602822f08b6) (ReplayFast.packedGroup 6 0x2fa411e800317fa00ac0058bb90a420f2a005c00317fa002c602802917be34e460a87cd184a0bbc1e48baa801700a45ef81f300122fa411e805300062ff401586d50fba358c5dc828305fa00bc36b8667001602140418bab032603f4023812b006603d407d4033820a2e4a017c009006500a6014802f0cc21b6c01d40419a22301201dc0031bf22ff2017c00917d2000c5fe8029047a00ac47982e7182a2ee469c8c0500122fa464d80dc805300245f4823d00a6000c5fe802b07f2103c2058c05182a303c69c845d1772185417f8c251bc61a2435e821b08b60a2a005c3f904e9002601d8bdf005200bc0058b6300062ff40048bab020a09145c9845d180a0fe402a80cd010e01245f8403b8052002c5b18a4f021604145c18b93008601b423240298076002c5b1800317fa00245d5803500522e4c02780410d96199c70e8081049e103c08b4041805200bc01d800b16c600245d5858700062ff40208c1f0ab601341f8843917e2071c1db824f0f822f7c189811a808300245d5800317fa153c1e74029805e00ec0058b6300062ff40048bab006a117460283f900aa020433086db0f3200a2017c03b00162d8c0018bfd00122eac01a8a4f181e102c025804117e20edc5ef824f00a201b43b2898308ca308401780431362049460287c10852071a028cc0f0016012c0208bf116c6093c004800317fa102c01d81230fb61f0427481c68097303c0888b628083002c5b18d61177201440018bfd081600ec0048bab006a020433086db0f32012201dc00b16c600245d581a1032a2fc46b08bb88017000c5fe8009175600d42c38a4f08862f7c0058b8300762e4c0208b931706303c081800317fa02942ab82690f0a04841bb866b04861b145f8884517da101c60a4041887a156c60f8041180a116c04f404184de000c5fe80350f5e1e141fa866d182a1a4430a8207184900ee2c38765184216f4607843d0ab60422005c00317fa293c2218bdf0aae019c662858713760e8c17e8009175600e401d800b0eca0a3408981a5173a30bc04b8c0507e210fc0b78c151772017c020403b887a30ca005cb930072019c2c389bb0012303c01d800b180a377c216809d068e1bfa005cbb900ae000c5fe8a4f08862f7c2ab858713760bf4033800917560f641f98041182a10fc03b800b0139010610f870c8017293c2218bdf00122eac5f881c1001602c201dc03900062ff4527844317be161c4dd806700122eac6b08bf11c3e30141f9800317fa090c6a9400b80062ff41f98243010d00262c381f50006293c528800b094a012c0048b6305be019c4dd803b1bbe305466283a3043e04ac0d682870f2e0c54010813b18e6098c276836f0152074427882ed19a900260258c0f00062ff452780790056102c0208bb900a201645ef8de700120bbc5f8806d184a066c14c855301022e54330405980822ee40258c0f00b2006e00d8bf080b3000c5fe840b0056016401440418096303c2c381f500062ff4527812b1ac201c44c48bf100120a0c1278bdf00b6301469c8c15034e01045c980a702d62e0a020c00317fa102c015804f020e024c0428b830cbe01043378d930041016e527807100122f7c6b08bf1049e000c5fe804b181e102c015807903ea015406a82990de9012e005800317fa016c5b1804b0872109460a8c05043e01546b08bf1049e0634014405985ce0924345404b80b2016c5b1800317fa002c25286c9180a0fe42c3855b183e07d4527821f1ac201c44c48bf10012012c12781a717be2e4c17c806e80b7002c25282df087a377c60a86ab043d01360018bfd0c42185c60a87cd1849012630b8c248017002c00dc61d184d002e0248b930036002c5b18bf10b0e012c6648989044e30145dc819b049e000c5fe83f911a2096440d404b8b0e156c60f8bf100062ff45278a51049e012c60280750e261b246ac800907462f7c026840f182a34e44c886150966124c6c8835506ca0b3c612815705b62e0c13f8320809b156c60f804f000614345fe404b8b0e156c60f800317fa0fe401582d90cc2197c65c8ceb155635ec5ef8e091841012600d800b16c62fc42c3800317fa293c036876513060024610824f17be00bc607845d0ab6301460f83f900aa15dc5558ced07c100be0018bfd081604444a9401b80162d8c5f88a4f07e2006c60280750012093c5ef800317fa3864014cc25004b183c613401b80162d8c02a83f100062ff4527802500da1d940048c2117be15dc00d83e0804b2fc40058b63049e0fc4012800b16c601541f88bf100062ff421c8c1507ba1b3c36b86db0cce1f3445b8c2505de2f7a012cb6300aa000c5fe802b05323634041400b83ea019c01d8cc50506002c355812b050e0fc4216802101fa038460280a31726016c6c183dc8017019c662858713760e8c527844317be2ee46c8831d00160fc42168c0500be000c5fe83dd00370834367400b807607d4033858713760b3c0108365198a0e8c527844317be0b7c60a800317fa2944617809d01c20a4c0058c051bbe2a0c0ae80e280170f641fa84c511a224140fe88e88007293c001804900362d8c0128c050096306c2ae8d5f086e305424d8c2500162fa42c3844312560bd40338ccb13762f7c6078bf1013a1aac19f817b05b60fec10f890480170094001804b1836357c60a801b16c610dc355821f098a)))) (q (q (ReplayFast.packedGroup 6 0x132400686b70f76121403a86790f7d015e242844714f2015c66940778176032c00c40758bda0182003c37f073e1c9c2848c7301e2001a036c5a901a62e7a02fc50500ea079c04b82dc8027024c03b8013003e1eec317805f0e861edc00f870909b206e202fc01f00be01b43d0832b0f4e020c3db406d803e286c3db405f803e017c3b5806d0f5620e41b986b714ca1a042d481e101a6007c3178071037a1cca036c01f010e1d0c384806c810f2f0c00f813500be1dac3db814f0f42175c3d381c909ae0d1455a8d1e80bf007c282805f0f56021c3db405f871a026409a8505003e0dcc1d786bb0cfa1edc0a387430352056426b805f1c8d026600f87b70a0a007c04c80870f550266242801f071a285426b8a1b0ba2315c3d083730f4e0ebc16486b906a21a8438383b505c618b4133878e812f02cc01640938026007c04980970f7601f43d54097803e0b1c399801f057a1e3c15883ab0f39024e00f87be80f316a407681bc8027004c03bc01f0eb501b600f87b68027004c00f806d0c121eda03ac0e501be0062036c013003e1ccc3db801f0e12328c04787aa80cf06fc0f24013803e004c3a1404f80f2352a009c01f0eb61edc00987bf12961e84027876b00ee01b43d586dd178619fc09a8e690e66019c3c0404f803e142c1d6804f070a1e3c04382bd0f5501c632281868027007c00980710ed5010e1c985e502c601d419582c91ca9004e00f894b0f42125c3d383a500261ccc73e814d028601e40f28c55008600ea03cc0e500f1004e00f80130f5631a4047c2bb0f1d004e1bf839f0025021e1bf839f009d016e034895d098d012e0348c2a803f016c043801f00961ee432083da8097016c0438643011e13fc0258e2d0ea9023e047864307660efc04987670ed21d144a5837f0e121d8471d873b0ec613340b1839301921a9c25740938c8607e41cc808f0c8613ec0498e2d0e81024e0b081df0d0a196c03684cb0a2d023e321807f09061eca038c39900e217d2043c7a909c20cea040c4811a3101fe26e833a80f3037c0148e7c8057347c24281cf039a00ac0bc83eb1c8d00ae015801907aa127a02dc05b0612016c03c807f090210343af407f9c8601fc23d8e8700f202043a2407f88f63a1c03c84311a32181400187570bca01fa042c4e10a2901e6042807909c21d0203cc08501fa01e2042ce431cc211ec74387b30faa01dc1a985e90ed1020e2f9806080b70b1c27d837b07661c5404187370002021438c81cb09ee0ac4392864701f2021c098805b0976287a043c4fb0c8e03e40c281810cb230ac02d4085876600041c682310d6e0af426487210e520e041c3883905621cac19280470e49020e31e83da81031d5c03b873880ff179c3a74079976a1c5203bc06d077627b203ac3bf0bca12c2038c6850cb601b2037c095023901b61df8161095d019e03d83370355017e0e483e500bd01860e484d7090a2ea402fc0011a3d01762398b488087010c37d80a8800f1424019805d06c60d6c0f4800718cd01760e4812d09ed016e23984668027004c2004059802607da02bc013014d0156009808e80a7004c0bb4051802611b2027c0130375013600981d28097004c0eb404980260172023c01301e5010e00980bc8083004c06040078026001a01ec013044100ee009817c806f004c105403580260812019c01301e900c600980ee805f004c361402d802605fa015c013029100a600981708043004c09340198042004e00982b90031004e01487770026099400c4029857a0062013c3830fa90096062850901d60b7200ec475018a115200dc4b509ed002e24284d70a020fa42f8400989b62d82001c0091836000c5fe800b0812303c1fb80f71809002e005800317fa002460d854b003a16ec2e28c21181e116c013800300362ff200ec00317fa002460d8031170600dc00e400b804a002c5b140258012094c60d400b8012306c0058025183e00ac5f48067005230840048c1b149e29441898565007a0b345c18211042609cc13882510b222fc460282e5061619cc4b08291172500ae004823b183500a60048c1b149e2944129823b048e09445b18be917be2fc401e827304510096004802c803700246488c1a8017091c5ef400980122fa40808025182a18840058b63004a30546dc8bb900522eac094800317fa00d400d8bf1032e09f4058402980162d8c0128c151b722ee421f801b00122fa46f38bf1063e0bfc11b88c4804b002c5b18029180a388c0f9801b00122fa40018bfd099600945d58de705de00ac61284a5098a154c55b806502560a1c36780bf0db600ea012c0250036000c5fe802f17e230942a98c95094a00ca017c00b16c600a4602801b00122fa40018bfd077200ba01dce0d170500ce0058b6300122fa40148c050036000c5fe802b17560094017c1f1184900ae5f8800917d2002c5b18029180a15fc71184230702006c528819f1772054c3cb8dcb11e100a62af85851579006e0018bfd07e20e5c60a83f5180a161400d8ccf17bd006e00480aa8017006c0048be900a6000c5fe802b047a00a4005869b0cca1ac44798085182a066c5dc8d39008100a60018bfd005600245f483f9081e102c6028c15181e34e422e80291771002e0048be9047a014c0018bfd0056002c36086cb0cce23cc0428c1503362ee469c80608053249c5c9400b8012) (q (ReplayFast.packedGroup 6 0x27c051885918d602741a28053156602a430280bf0142202a05fc0e104122f32054cc4f04a6091c5b68bbd186102866358053013a0d1455980df062e02841048605179a38a45d1409d873a0c9464483ed1029014e1a2805280ab005404e405380aa030406183a307da31ac68a835506b20d6c1be831b063a0a5406680a9019e014c42c80bf01aa0ae447140d5866e2f340fe807a817f0ae4415405380a6036405f811a819f1204090804102620c32061c3a301cd03061478dca816f02dc0e581eb01ba0acc47e40b7816a072c06e8802816b0bec0f580bc8013134c00483d6815702bc41d883680eb02ac03a83c708f902ae03a80ab08160fcc5bb40ab96e60ffc6294099871a02aa047c08f0182239a04ac32b120d024647188ef105623b424b88e4811f0a9c15e88f6810f0ce44624085810a245a014c029010e07ac47c408785f6021a045c2bd11d5021e15889188103218471588da805313fc23d80eb08260204014846707661624547402780f6009c16180b680f701ec42e84e110bd01ee19d885e800b001408a836b06b2008c2cf82791b0901de1bf80770f8a07544014077800e1f443fc87f5100601bc40280c9092e178c030802a80df18fc0c74049809239a442a404990aa1f444b2825f06fa033c34383b48033021c04785bd0b8a3192009c00100f5004605a80990022031c06a80bf091a022c169852f01223a0c1eb8141009217642504011818e11d4008807708a9004604c809101aa025406380190a563a0c0db83d7002600440374095818e11d409280c708ea025404887111cb202d40638e6b01d2024411680f0817313741b440218c5218ac010406f80de21b204cc0c7079901be1bd886700de0dec05c837310f2215404c886880df01bc1bd85ef0562218a060c2b111b902e61a1806f86f601bc16188c080df0dec03780c10a0e0dcc1a3887b10aa0ac443180ed01860ccc05c82bd10bd030643c887b10aa030443440d188ea03b428080bb01a20482079c2c11041017e15a882080230df41a783b106ba03c41af80c704ee03cc008805e81e30e0414f40e388f62a6a05dc0e901e102d605a80ba80af015c009405580aa3452070ce29177a071a02ac35701da38ca00ec37503fa0ca454940198faa0d5c73e813d028a0314304847501c6006402a801c81330c9c0b48098816f0b1c3e940a984c6038405b80a881eb0e841a440f388ea031c09280bb017f024405f401d803a031472c40f18a0211d473c40d5818e0352069c0d3037903be0e480dc81cb0af441140df89562ef44fe40dd9a3e015e000847100ae056a06dc0eb1cd501be075850902ea104c0b6817308ea119c020846b00de30aa04dc711013601da06cc16f0ca9006623a80e30032047205ec0bd11ee0ab4466403581da00d414d40d5812a0baa068c07b008103365d38bbd0235032e46082c911910326318870f0d4a0a72061c155075d0066074801881830b241938884817f022c00c406f88f201ba05ec2c3056222d205dc26101c502ce15882a7104902c627f8e2e815f02bc1968cb6815f205c19988348157197473140a78b7a3062052c18b0789019e164838f0662019a051c3451911027e1bf87ee807b0e2c01e405789aa015a043c5c3010d026e31482d080b7108402d409987161102023c381008d01b603681e08107181c30f8082812f140c1d340938b763032009c5010025023e0438c5d0b76318a043c5b70b82317a041c0870a022ea4041800106dd021e27982d506dd020e16a84bf09860fac653407b839a291a03bc5a50b46008202fce4900bd01d65bd83c707823142033c217060d005e00b83ee80bf29fc22b403b85e61962019c03307ad00ae015803a8017002c11940518016195a027c5271cae32c2021c00108c100ee02180310075010e01d847309f6021448d403d865e25ba015c2c7005500ee015803b18d221e201dc2bf11d900de4c38c928067004424740318c860f6a015c02b0fd20ae43ef402b8f9200c401587fa8063033c64c402d869629f2015c2c30fbd00a628480eb08ea11aa00fc37d0fdd004e26c802a8017007c3db801f0eb600a4016876b0026132c005874303aa0d541a98e811316051405d8077006e019a005c01f005a1dac014875b0026132c00587bb099a1ec453c83d108e21224229828900ee00cc1f38dc28017007c3ad802903922854005803d0c56347a016c029003e1d6c018801f00521d6c016873318ce0e14047402d871600ec00f80290eb600b448981d90f420d6c061801f0eb6072434089ed1a3e1eea01dc01f0e86007c3ad87090f56328c3c7803b05761cca01dc01f0c121d6a018cbc30f5500b600f80c50eb500a600f875b0052051c3a1814f0286007c3ad80c500ee033c399801f0f1e1e841df8781174e01ec0fe8bd100d22d4a014c01f0eb600a464c87aa8053007c3ad814d028600a41c6838b07121efc3b580510f3900a600f875b029a050c03a876b00521e7401687bb00be0abc399402d803e1d6c0a38743002613344ab87b08053007c3ad81470e8605340a18013077a0efc01883a914d200a401687bb099a1ec41e8803b0f7e013c27a896d0e6601cc5b78ba101fe2e2a01dc01f0eb6051c3a1814d028600c41d48a69005a1eec0a787a100861e9c01d81e4805b141401681ec80eb007c3ad814f0f42051c3a180130996) (ReplayFast.packedGroup 6 0x3b4068803a80cf30ac32c4065885601860038e8302260172017c007090213ec017805d0226023411180ae805f001c27d806900b600bc1114059800e13ec726861b0b61015e0638058809b149c003404989ca001a00ec47b000d004602b8076800f0134003801108ea01240768121000e0044062801c80930124047405f88ea048a026cc690039012600380111cd20072020c5eb152d007e44d800b807e0132003c969000e02a4014801d03920374426400781fa007c00e896501fa0194005802b0326001c04f889700920b1415f82b30c7e024405383250082017a024c00b000e027c4b280fd00560284447849711320acc7368888801702dc0058049057e221a024c0fd00ca01b43228049001701c4005834507360ec41be88a6801701c4030806d124a03bc005406180e2007407e8065072a25940ed819303920dfc033806111fa0e741f6808304be229a033c62f0bc6181c03380c907620e7447a4067920225cc4834041938a0252009c4fb017609b40098040809b01140924025804a001c02680990021015e03e807280a72d640498b5e80a3014c028809701262daa029cc4916d20034626405196ce01fc62540379792025c5e3403187461b245518d26805b00c40168bfb0102300a016c093010e2fd200fc969002100763f8807b0156002c0518858801725c4008805310c607ac42a801f10d2002c4338e711016057c1ce83490c7e21ec4e289ab00f221e2005c05310c607ac42a801f10d239b443d89c5001621e4405805710ed002e00f88690592014c43181eb10aa0e441ce802d013601ec3ac832b02be00dc649809d0d061a1434f83510d4a097412d83070afa216419582c903fa007410c82e1001604e409b805080a700b4042807a805b0304405837d12e2004400f80b510aa01d4029802d0696218c1208e7b10f5014e00f80c1101625c400880b510ce014c431885910d2215403a8c931ca2019a029c05300de21ea029c01f10d207ac42a83910182202c03a839d10ce0cac1648c930d0a1a941838215136d007e00f886300a602aa00fc01f054e01ea055c97100210216150885880930124159888880eb21a40af885480bf322447a403198022fdc0428c0a805300c4427802900ea20fc02f89c51021017e1cf850900be07a203ac01f006201d4734880a80eb00c4008882b056e207a02fc03100ea02d402f818b1056014c153883080eb00c403a818b013e202a03ac03103d60044159883080bf0df405a87ef031501660598059105d00a602f80750052210415e882a80eb017c03a8011030e18fc163884080eb0eac40f82ad1061017e055884310a2017c41680b101fa0ac403a40b18156210c07987c680eb01d4419405f8156017c42140af9d0618d46798124815700c442840758f8e120406380ab023e13ec21d863508ce131c23585af00e902ae07687c680e701dc03988c3065622ea039c83b00e502a606088a6813307ac07e82c70131029e06588d70e022322052c589139d026e1bc807a813302643ec82ad0fd9026616282b3115d01c60368070801b1044006409788160032049c4090019022e202800c81130ffc006408787fa0032042c3f7001902061f9800c80ff105c00640218042022203ec339066a0cbc45c4077815e02ac40c4075818e298404d406d884e39fc03e80bc80cb061c00840298c7e00a202cc0b301c901560328054807b00f42e28092807b029c605402981ea063a013c44500ea0032008c0110f96252c4014011817e1fac05487cb013e01da006c02700220034734880118d20afc475401180620036006891908e613ec042400d8586030c15e8011004e00347158827176a139c008400d807a064c0088029176a137430f800d032601b40c5864f068100f631c80118022200416088d2802300f4008808a807b21241b98029112600f4490808107c500f648f848500fe248c01e85f90a06025c00084d7097e118c02c403d909201b41b98029007a224a03fc07f016e01fc1b98921014a02642f28086814b01fc424832f010f179c036407f9092224c03f8893071a0dcc04383af14ca1adc2d4868101a60782043c84901030ce4469407f8326076c1b9803d001a01b2039c33111fd011e664831f063601cc0978188804f39744358873004e214c058886e804f009c4388873008e01b44e2887509fa01fc2738e7680ff3974435887303b6009c438804700da271443a86410149011e72e886b10e6190c1a2804710123974435833d17e6219419b8856808f21cc273833b10e5009e03f8872801b00341618882801b00041c5800d010e03341588839057a13240408325008e009c46f40479c56011c43240cd8d6e1a044f688711c5623a415a88d0810f202471582bd104d0036015808700020dcc1f1800d064a0b1c63c8c8f008e1fca061c2c70fb5021e16387c280db0334067890906e6035444680c3107a01b4485808707c501b6067890901aa0334061890d09ba0364036851b121d0366066847b1219035601480cd819a2424067c0311219033616387f681870c24486406d907a021c446883d071a0dcc1f183af14ca242c35b868100d901de03b87ca818303046348011058a1f2a060cc6910b102fe63487ca81530af43fe40a3818e11d4090886d01da0aa443140a19116001c433409d87221abc12b81dc80a7014c321863680a7))) (q (ReplayFast.packedGroup 5 0xac01386c900ae00440e480250002005c3e08819101a05a4157881710260c7c00a80308023004c0248003001e014402580270d92004200bc0490096000c00780270d9227f2008c9c1100d00260248003001e004c010800900160032007c00f00d2018c02e400f8026000c024804b001e01b44eb400f8006114a005c0510336014c5ae40038052004c005804b0056012400780610c3618140028003002212b46008c0300fe2d6c01f8ad100b900465d88bb7010e2eca005c04900ae01940058e57003a007c00780190a5a00ec02e400f8092012c00986c9001e0d9c1b087cf06320042007c04b00ae012400d800f1cae000400b401b8096015c02483ef185614dc295805f0066010a008c04900ae37bc009884b06b20d9c1788007002228aa00ac2cf0b9601c2003c02300c100160258007014a00846de80050c3e01d2002c00100ae001c0528021000a00f402e806b00350016016802f00ae001c0098001014a018402c805d009e01ac0028765002a13dc1d280410969006e02283d7033214bc00d400780ae008400387950a8202b402f84b5008500be025802f0042015c00981831cae0132017c02100ae01141eb852f096a0004025803509ee00bc01b4035839600da016c0211b7a015c092804507ae14bc25a8123000201ac0cc80708043015c039802d004e12e425e89cf0a821b2401e80d70a5612d401a80390026011c30f8020808f01bc023836300e100e60168027097201cc0378036805b01cc0d98d3b0072036c0d98055097200b2039cd0d00ae009c25c84bd0a821b2406b84b5000201c201bc013031500360398037001a01fc5e2407580f201d403b808916fd01e66308c5901162df203bc08700e9007600e800b07ad008600e8020807703a401d4017809a01c402283d70a5e14ac00b848e80eb316c03f8b7880e72d3c5a6809316a1001e68d800680e30c34003406f81c6001a027c04f000d0196206800680bb0174003406187b6001a02fc659000d0166287800680af1384003404b89ba001a01ec4fb000d00be27f8006805311cc00340238c86001a010c519000d004e27380068013001c02c8481007a001c27d8481001211442938021022639340098b49086a012a010c0070012149c02f80ed0052015a004c0070902167c01180610c6a3a0c092800709f6120401f802100ba03a47268009086a00ba010c58900410186003844f00ca01bc0308069002600ba037c00700b2113c240806e80cb001c02c844f00ce1204032806f9ad6009a033c33b000d00a6033802880db00bc034806080cf02e4003402f800e000419d802f1962018408980668077001c240800109f6) (q (ReplayFast.packedGroup 1 0x16c5b240038052000430f86210092304460e8087180d000601480010c360182000c0030092003c002800d0016000c0078049001a004c003804b0012) (ReplayFast.packedGroup 0 0x670052000430f86210092012c02b800318223074049807f17fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21753 : (runProg 6 (evenMask 217) (s21753,get4 s21753 0) p21753).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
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
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h24 h46 h56 h62 h64 h80 h84 h102 h103 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u48 := (R u62 (R u46 (R u45 Z2332 45) 46) 62)
  have u42 := (R u62 (R u46 (R u45 Z2335 45) 46) 62)
  have u14 := (R u62 (R u46 (R u45 Z2339 45) 46) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s21753 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4863 u48 48),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z905,Z6242,Z905,Z905⟩,⟨Z1826,(R (R Z7453 u16 16) u80 80),Z1826,Z1826⟩,(R u124 Z3081 124)⟩,⟨⟨Z163,(R Z5196 u84 84),Z163,Z163⟩,⟨(R Z1147 u88 88),Z6408,(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u102 Z2071 102),Z3460⟩,⟨⟨(R u24 Z356 24),(R Z5593 u48 48),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1369,Z6594,Z1369,Z1369⟩,(R u109 (R u103 Z2419 103) 109),Z3861⟩,⟨⟨Z555,Z6064,Z555,Z555⟩,⟨(R u93 Z1531 93),(R (R Z6932 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2602 113),(R (R Z4295 u48 48) u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4951 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z962,Z6288,Z962,Z962⟩,⟨Z1848,(R (R Z7484 u16 16) u80 80),Z1848,Z1848⟩,(R u124 Z3098 124)⟩,⟨⟨(R Z193 u84 84),(R Z5316 u84 84),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u24 Z1202 24),Z6444,(R u24 Z1202 24),(R u24 Z1202 24)⟩,(R Z2185 u110 110),Z3564⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z5774 u48 48),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1411,Z6636,Z1411,Z1411⟩,(R u49 Z2494 49),Z3991⟩,⟨⟨Z579,(R Z6100 u64 64),Z579,Z579⟩,⟨(R u93 Z1583 93),Z7128,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u62 (R u56 Z2749 56) 62),(R Z4451 u48 48)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5007 u48 48),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z999,(R (R Z6328 u16 16) u80 80),Z999,Z999⟩,⟨Z1865,Z7553,Z1865,Z1865⟩,Z3300⟩,⟨⟨(R u102 Z286 102),(R (R Z5347 u48 48) u84 84),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u24 Z1218 24),Z6524,(R u24 Z1218 24),(R u24 Z1218 24)⟩,Z2237,Z3632⟩,⟨⟨Z489,Z5980,Z489,Z489⟩,⟨(R u124 Z1443 124),(R Z6688 u64 64),(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u113 Z2518 113),(R Z4095 u42 42)⟩,⟨⟨(R Z614 u80 80),Z6146,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7311,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u56 (R u24 Z2853 24) 56),(R Z4735 u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5105 u14 14),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1076 93),Z6366,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2021 103),(R Z7807 u64 64),(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z3352⟩,⟨⟨Z329,(R Z5436 u42 42),Z329,Z329⟩,⟨Z1328,Z6560,Z1328,Z1328⟩,(R u124 Z2280 124),Z3726⟩,⟨⟨Z519,Z6018,Z519,Z519⟩,⟨(R u93 Z1491 93),(R (R Z6790 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2553 113),Z4203⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z6198,(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨Z1789,(R (R (R Z7410 u16 16) u64 64) u80 80),Z1789,Z1789⟩,(R Z2997 u126 126),(R (R Z4794 u48 48) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4911 u14 14),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z927,Z6256,Z927,Z927⟩,⟨Z1830,(R (R Z7461 u16 16) u80 80),Z1830,Z1830⟩,(R u124 Z3086 124)⟩,⟨⟨Z167,(R Z5230 u48 48),Z167,Z167⟩,⟨(R u24 Z1158 24),Z6416,(R u24 Z1158 24),(R u24 Z1158 24)⟩,(R u109 Z2116 109),Z3488⟩,⟨⟨(R u24 Z363 24),Z5653,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1383,Z6602,Z1383,Z1383⟩,(R u109 (R u103 Z2423 103) 109),Z3875⟩,⟨⟨Z560,Z6074,Z560,Z560⟩,⟨(R u29 Z1555 29),Z6953,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2613 113),Z4326⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4960,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z985 u84 84),(R (R Z6300 u16 16) u80 80),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1852,Z7490,Z1852,Z1852⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z244 u101 101),(R Z5326 u84 84),(R Z244 u101 101),(R Z244 u101 101)⟩,⟨(R u24 Z1206 24),Z6496,(R u24 Z1206 24),(R u24 Z1206 24)⟩,Z2198,Z3581⟩,⟨⟨(R u1 Z408 1),Z5956,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1415,Z6648,Z1415,Z1415⟩,(R u49 Z2505 49),Z3999⟩,⟨⟨(R Z588 u16 16),(R (R Z6112 u16 16) u80 80),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1593 93),(R (R Z7195 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2787,(R Z4527 u42 42)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5016 u48 48),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1003,(R (R Z6336 u16 16) u80 80),Z1003,Z1003⟩,⟨(R u102 Z1962 102),Z7689,(R u102 Z1962 102),(R u102 Z1962 102)⟩,Z3318⟩,⟨⟨Z290,(R (R Z5358 u48 48) u84 84),Z290,Z290⟩,⟨(R u29 Z1255 29),Z6534,(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2241,Z3639⟩,⟨⟨Z500,Z5992,Z500,Z500⟩,⟨Z1451,Z6729,Z1451,Z1451⟩,(R u49 Z2524 49),(R (R Z4128 u14 14) u84 84)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6164,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1734 u38 38) u42 42),Z7371,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,(R u113 Z2921 113),(R Z4762 u14 14)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5133 u14 14) u48 48),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1107 24),Z6378,(R u24 Z1107 24),(R u24 Z1107 24)⟩,(R u103 (R Z2026 u101 101) 103),Z3373⟩,⟨⟨(R u103 Z333 103),Z5467,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1348,(R Z6568 u64 64),Z1348,Z1348⟩,(R u124 Z2288 124),Z3756⟩,⟨⟨Z531,(R Z6026 u64 64),Z531,Z531⟩,⟨(R u93 Z1495 93),Z6831,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2557 113),(R Z4227 u42 42)⟩,⟨⟨(R Z773 u80 80),Z6206,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u103 Z1808 103),(R (R Z7421 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u124 Z3026 124),Z4807⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4932 u48 48),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z933 u84 84),Z6264,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1834,(R (R (R Z7467 u16 16) u64 64) u80 80),Z1834,Z1834⟩,(R u124 Z3090 124)⟩,⟨⟨Z178,Z5271,Z178,Z178⟩,⟨Z1191,Z6424,Z1191,Z1191⟩,Z2164,Z3495⟩,⟨⟨(R u24 Z372 24),(R Z5687 u42 42),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1395,Z6612,Z1395,Z1395⟩,Z2469,Z3885⟩,⟨⟨Z564,Z6082,Z564,Z564⟩,⟨(R u29 Z1565 29),(R (R Z7068 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2617 113),(R Z4352 u48 48)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4974 u48 48),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z991,(R (R Z6312 u16 16) u80 80),Z991,Z991⟩,⟨Z1857,(R Z7521 u64 64),Z1857,Z1857⟩,(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨⟨(R Z270 u38 38),(R Z5330 u84 84),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z6504,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,(R (R Z2215 u41 41) u47 47),Z3591⟩,⟨⟨(R u65 Z447 65),Z5964,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1421,Z6658,Z1421,Z1421⟩,(R u113 Z2509 113),Z4028⟩,⟨⟨Z599,Z6126,Z599,Z599⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z7298 u16 16) u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u103 Z2833 103),(R Z4571 u48 48)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5050 u48 48),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1007 24),(R (R Z6344 u16 16) u80 80),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u110 110),Z7733,(R (R u102 (R Z1971 u101 101) 102) u110 110),(R (R u102 (R Z1971 u101 101) 102) u110 110)⟩,Z3323⟩,⟨⟨Z294,(R Z5376 u84 84),Z294,Z294⟩,⟨(R u93 Z1293 93),Z6542,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R (R Z2266 u42 42) u60 60),Z3645⟩,⟨⟨Z506,Z6000,Z506,Z506⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z6773,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u49 Z2529 49),(R Z4152 u14 14)⟩,⟨⟨Z714,(R (R Z6176 u16 16) u80 80),Z714,Z714⟩,⟨(R u102 Z1749 102),(R (R Z7402 u16 16) u80 80),(R u102 Z1749 102),(R u102 Z1749 102)⟩,Z2946,(R Z4779 u48 48)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5151 u14 14),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1128,Z6386,Z1128,Z1128⟩,(R u103 (R u102 Z2057 102) 103),Z3384⟩,⟨⟨(R u103 Z341 103),(R Z5516 u48 48),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1354,Z6576,Z1354,Z1354⟩,(R u109 Z2321 109),Z3794⟩,⟨⟨Z542,Z6038,Z542,Z542⟩,⟨(R u29 Z1501 29),Z6840,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2577 49),(R Z4260 u84 84)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6218,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1818,(R (R Z7442 u16 16) u80 80),Z1818,Z1818⟩,(R u124 Z3033 124),(R Z4821 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4941 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z944,Z6276,Z944,Z944⟩,⟨Z1838,(R (R Z7475 u16 16) u80 80),Z1838,Z1838⟩,(R u124 Z3094 124)⟩,⟨⟨Z189,(R Z5306 u48 48),Z189,Z189⟩,⟨(R Z1196 u88 88),Z6432,(R Z1196 u88 88),(R Z1196 u88 88)⟩,Z2177,Z3501⟩,⟨⟨Z392,(R Z5712 u48 48),Z392,Z392⟩,⟨Z1407,Z6624,Z1407,Z1407⟩,(R (R Z2485 u80 80) u110 110),Z3983⟩,⟨⟨Z569,Z6092,Z569,Z569⟩,⟨(R u29 Z1569 29),Z7085,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R (R Z2677 u84 84) u120 120),Z4383⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4986 u48 48),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z995 24),(R (R Z6320 u16 16) u80 80),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1861,Z7529,Z1861,Z1861⟩,Z3261⟩,⟨⟨Z281,(R Z5340 u84 84),Z281,Z281⟩,⟨(R u56 (R u24 Z1214 24) 56),Z6512,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,Z2224,Z3615⟩,⟨⟨Z473,(R (R Z5972 u16 16) u80 80),Z473,Z473⟩,⟨Z1430,Z6668,Z1430,Z1430⟩,(R u113 Z2513 113),(R Z4051 u14 14)⟩,⟨⟨Z606,Z6136,Z606,Z606⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z7305 u16 16) u80 80),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u56 Z2846 56),(R Z4671 u42 42)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z5083 u14 14) u48 48) u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1044 29),Z6352,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z2008 103),(R Z7775 u64 64),(R u103 Z2008 103),(R u103 Z2008 103)⟩,Z3328⟩,⟨⟨(R Z322 u39 39),Z5420,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1321,Z6552,Z1321,Z1321⟩,Z2272,Z3719⟩,⟨⟨Z512,Z6008,Z512,Z512⟩,⟨(R u93 Z1487 93),(R (R Z6783 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2549 113),(R (R Z4169 u14 14) u48 48)⟩,⟨⟨(R Z722 u110 110),Z6184,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1765,(R (R Z7406 u16 16) u80 80),Z1765,Z1765⟩,(R u124 Z2975 124),(R Z4788 u84 84)⟩⟩,⟨⟨⟨Z141,(R (R Z5178 u14 14) u48 48),Z141,Z141⟩,⟨(R Z1143 u88 88),Z6394,(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u103 Z2063 103),Z3422⟩,⟨⟨(R u103 Z346 103),(R Z5546 u48 48),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1358,Z6586,Z1358,Z1358⟩,(R u109 Z2409 109),Z3847⟩,⟨⟨Z547,Z6048,Z547,Z547⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z6855 u64 64),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u49 Z2588 49),(R Z4272 u84 84)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z6234 u16 16) u80 80),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1822,(R (R Z7446 u16 16) u80 80),Z1822,Z1822⟩,Z3044,(R Z4844 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4884 u42 42) u48 48),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z906,Z6244,Z906,Z906⟩,⟨Z1827,(R (R Z7455 u16 16) u80 80),Z1827,Z1827⟩,(R u124 Z3083 124)⟩,⟨⟨Z164,(R Z5198 u84 84),Z164,Z164⟩,⟨Z1148,Z6410,Z1148,Z1148⟩,Z2074,Z3462⟩,⟨⟨Z357,(R Z5610 u42 42),Z357,Z357⟩,⟨Z1370,Z6596,Z1370,Z1370⟩,(R u109 Z2420 109),Z3866⟩,⟨⟨Z556,Z6066,Z556,Z556⟩,⟨(R u93 Z1532 93),(R (R Z6944 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2603 113),(R (R Z4296 u48 48) u84 84)⟩⟩,⟨⟨⟨Z35,Z4952,Z35,Z35⟩,⟨Z979,(R (R Z6294 u16 16) u80 80),Z979,Z979⟩,⟨Z1849,(R (R (R Z7485 u16 16) u64 64) u80 80),Z1849,Z1849⟩,(R u124 Z3099 124)⟩,⟨⟨Z194,(R Z5317 u84 84),Z194,Z194⟩,⟨(R u24 Z1203 24),(R Z6446 u64 64),(R u24 Z1203 24),(R u24 Z1203 24)⟩,(R Z2187 u110 110),Z3572⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z5782 u48 48),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1412,Z6638,Z1412,Z1412⟩,(R u49 Z2496 49),Z3994⟩,⟨⟨Z580,Z6106,Z580,Z580⟩,⟨(R u93 Z1590 93),(R (R Z7173 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u102 Z2770 102),(R Z4452 u48 48)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5011,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1000 24),(R (R Z6330 u16 16) u80 80),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1866,Z7555,Z1866,Z1866⟩,(R u124 Z3309 124)⟩,⟨⟨Z287,(R Z5352 u84 84),Z287,Z287⟩,⟨(R u56 (R u24 Z1219 24) 56),Z6528,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,Z2238,Z3633⟩,⟨⟨Z492,Z5986,Z492,Z492⟩,⟨Z1445,Z6692,Z1445,Z1445⟩,(R u113 Z2519 113),(R Z4103 u48 48)⟩,⟨⟨Z615,Z6148,Z615,Z615⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7314,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u56 (R u24 Z2856 24) 56),Z4741⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5110 u14 14) u48 48),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1082 93),Z6368,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2022 103),Z7808,(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z3355⟩,⟨⟨(R u103 Z330 103),(R Z5438 u48 48),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1329,Z6562,Z1329,Z1329⟩,(R u124 Z2284 124),Z3729⟩,⟨⟨Z522,Z6020,Z522,Z522⟩,⟨(R u93 Z1492 93),(R (R Z6791 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2554 113),Z4207⟩,⟨⟨Z768,Z6200,Z768,Z768⟩,⟨(R Z1791 u39 39),(R (R Z7412 u16 16) u80 80),(R Z1791 u39 39),(R Z1791 u39 39)⟩,Z2999,Z4799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4916 u14 14) u48 48),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z930 u84 84),Z6258,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1831,(R (R Z7462 u16 16) u80 80),Z1831,Z1831⟩,(R u124 Z3087 124)⟩,⟨⟨Z172,(R Z5242 u48 48),Z172,Z172⟩,⟨Z1167,Z6418,Z1167,Z1167⟩,(R u109 Z2122 109),Z3489⟩,⟨⟨(R u24 Z365 24),Z5666,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1388,Z6604,Z1388,Z1388⟩,(R u109 Z2424 109),Z3880⟩,⟨⟨Z561,Z6076,Z561,Z561⟩,⟨(R u29 Z1556 29),Z6992,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2614 113),Z4348⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4961 u48 48),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z986 u84 84),(R (R Z6306 u16 16) u80 80),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1853,Z7491,Z1853,Z1853⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z247,(R Z5327 u84 84),Z247,Z247⟩,⟨(R u24 Z1207 24),Z6498,(R u24 Z1207 24),(R u24 Z1207 24)⟩,Z2199,Z3582⟩,⟨⟨(R u65 Z434 65),Z5958,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1416,(R Z6650 u64 64),Z1416,Z1416⟩,(R u113 Z2506 113),Z4003⟩,⟨⟨(R Z591 u16 16),Z6114,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1594 93),(R (R Z7200 u16 16) u80 80),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u56 Z2796 56),(R Z4535 u48 48)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5036 u42 42),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1004,(R (R Z6338 u16 16) u80 80),Z1004,Z1004⟩,⟨(R u102 Z1963 102),Z7691,(R u102 Z1963 102),(R u102 Z1963 102)⟩,Z3319⟩,⟨⟨(R u102 Z291 102),(R Z5363 u84 84),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u93 Z1281 93),Z6536,(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2242,Z3641⟩,⟨⟨Z501,Z5994,Z501,Z501⟩,⟨(R u124 Z1452 124),(R (R Z6749 u16 16) u80 80),(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u49 Z2525 49),(R Z4130 u14 14)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z6168 u64 64),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1735 u38 38),(R (R Z7398 u16 16) u80 80),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u113 Z2933 113),(R (R Z4763 u14 14) u48 48)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5138 u14 14),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1108 24),Z6380,(R u24 Z1108 24),(R u24 Z1108 24)⟩,(R u103 (R Z2027 u101 101) 103),Z3375⟩,⟨⟨(R u103 Z335 103),(R Z5468 u48 48),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1349,Z6570,Z1349,Z1349⟩,Z2290,Z3763⟩,⟨⟨Z536,(R Z6028 u64 64),Z536,Z536⟩,⟨(R u93 Z1496 93),Z6833,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2558 113),(R Z4235 u48 48)⟩,⟨⟨(R Z774 u80 80),Z6208,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u103 Z1809 103),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u124 Z3029 124),(R Z4808 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4938 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z934,Z6268,Z934,Z934⟩,⟨Z1835,(R (R Z7468 u16 16) u80 80),Z1835,Z1835⟩,(R u124 Z3091 124)⟩,⟨⟨Z182,(R Z5272 u48 48),Z182,Z182⟩,⟨Z1192,Z6426,Z1192,Z1192⟩,Z2166,Z3496⟩,⟨⟨Z380,(R Z5693 u48 48),Z380,Z380⟩,⟨Z1396,Z6614,Z1396,Z1396⟩,Z2478,Z3886⟩,⟨⟨Z565,Z6084,Z565,Z565⟩,⟨(R u29 Z1566 29),(R (R Z7080 u16 16) u80 80),(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2628,Z4378⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4978,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z992,(R (R Z6314 u16 16) u80 80),Z992,Z992⟩,⟨Z1858,Z7522,Z1858,Z1858⟩,(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨Z275,(R Z5334 u84 84),Z275,Z275⟩,⟨(R u56 (R u24 Z1211 24) 56),Z6506,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,Z2217,Z3596⟩,⟨⟨Z455,Z5966,Z455,Z455⟩,⟨Z1424,Z6660,Z1424,Z1424⟩,(R u113 Z2510 113),(R Z4031 u48 48)⟩,⟨⟨Z600,Z6130,Z600,Z600⟩,⟨(R Z1654 u88 88),(R (R Z7299 u16 16) u80 80),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R Z2835 u120 120),(R Z4651 u42 42)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5063 u14 14),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1008 24),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u110 110),Z7735,(R (R u102 (R Z1972 u101 101) 102) u110 110),(R (R u102 (R Z1972 u101 101) 102) u110 110)⟩,Z3324⟩,⟨⟨Z300,(R (R Z5377 u48 48) u84 84),Z300,Z300⟩,⟨(R u93 Z1299 93),Z6544,(R u93 Z1299 93),(R u93 Z1299 93)⟩,Z2269,Z3647⟩,⟨⟨Z507,Z6002,Z507,Z507⟩,⟨(R u93 Z1484 93),(R (R Z6779 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2530 49),(R (R Z4162 u14 14) u42 42)⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z6178,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u102 Z1751 102),(R (R Z7403 u16 16) u80 80),(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R u62 Z2953 62),(R Z4784 u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5152 u14 14) u48 48),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1139,Z6388,Z1139,Z1139⟩,(R u103 (R u102 Z2058 102) 103),Z3385⟩,⟨⟨Z343,Z5522,Z343,Z343⟩,⟨Z1355,Z6578,Z1355,Z1355⟩,(R u109 Z2323 109),Z3799⟩,⟨⟨Z543,(R (R Z6042 u16 16) u80 80),Z543,Z543⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6842,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u49 Z2578 49),(R Z4262 u84 84)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6224,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1819,(R (R (R Z7443 u16 16) u64 64) u80 80),Z1819,Z1819⟩,(R u124 Z3035 124),Z4828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4942 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z957,Z6278,Z957,Z957⟩,⟨Z1845,(R (R Z7477 u16 16) u80 80),Z1845,Z1845⟩,(R u124 Z3095 124)⟩,⟨⟨(R Z190 u84 84),(R Z5313 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1197 u88 88),Z6434,(R Z1197 u88 88),(R Z1197 u88 88)⟩,Z2182,Z3505⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z5732 u42 42),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1408,(R Z6626 u64 64),Z1408,Z1408⟩,(R (R Z2487 u80 80) u110 110),(R Z3986 u84 84)⟩,⟨⟨Z573,Z6094,Z573,Z573⟩,⟨(R u93 Z1580 93),Z7086,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2682 49),(R Z4402 u48 48)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4991,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z996 24),(R (R Z6322 u16 16) u80 80),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1862,Z7532,Z1862,Z1862⟩,Z3263⟩,⟨⟨(R u102 Z282 102),(R Z5341 u84 84),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u24 Z1215 24),Z6516,(R u24 Z1215 24),(R u24 Z1215 24)⟩,Z2230,Z3616⟩,⟨⟨(R Z483 u42 42),Z5974,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R Z1437 u60 60),(R Z6672 u64 64),(R Z1437 u60 60),(R Z1437 u60 60)⟩,(R u113 Z2514 113),Z4055⟩,⟨⟨Z611,Z6138,Z611,Z611⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u56 (R u24 Z2847 24) 56),(R Z4675 u48 48)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5092 u14 14),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1050 29),Z6358,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u103 Z2009 103),(R Z7786 u64 64),(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z3333⟩,⟨⟨(R Z323 u39 39),Z5421,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1322,Z6554,Z1322,Z1322⟩,Z2273,Z3722⟩,⟨⟨Z513,Z6012,Z513,Z513⟩,⟨(R u93 Z1488 93),(R (R Z6784 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2550 113),(R (R Z4171 u14 14) u48 48)⟩,⟨⟨Z724,Z6192,Z724,Z724⟩,⟨(R Z1786 u39 39),(R (R Z7407 u16 16) u80 80),(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R u124 Z2976 124),(R Z4789 u84 84)⟩⟩,⟨⟨⟨Z158,(R (R Z5186 u14 14) u48 48),Z158,Z158⟩,⟨(R Z1144 u88 88),Z6396,(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u103 Z2065 103),Z3430⟩,⟨⟨Z347,(R Z5566 u42 42),Z347,Z347⟩,⟨Z1359,Z6588,Z1359,Z1359⟩,(R u109 (R u103 Z2410 103) 109),Z3854⟩,⟨⟨Z548,Z6050,Z548,Z548⟩,⟨(R u93 Z1527 93),Z6857,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2589 49),(R Z4274 u84 84)⟩,⟨⟨Z883,(R (R Z6236 u16 16) u80 80),Z883,Z883⟩,⟨Z1823,(R (R Z7447 u16 16) u80 80),Z1823,Z1823⟩,Z3051,Z4853⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4897 u48 48),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z907,Z6252,Z907,Z907⟩,⟨Z1828,(R (R Z7459 u16 16) u80 80),Z1828,Z1828⟩,(R u124 Z3084 124)⟩,⟨⟨Z165,(R (R Z5203 u48 48) u84 84),Z165,Z165⟩,⟨(R u24 Z1154 24),Z6412,(R u24 Z1154 24),(R u24 Z1154 24)⟩,(R u109 Z2110 109),Z3463⟩,⟨⟨(R u24 Z359 24),Z5611,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1380,(R Z6598 u64 64),Z1380,Z1380⟩,(R u109 Z2421 109),Z3868⟩,⟨⟨Z557,Z6068,Z557,Z557⟩,⟨(R u93 Z1534 93),Z6949,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2604 113),Z4314⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4955,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z983 u84 84),(R (R Z6296 u16 16) u80 80),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1850,(R (R Z7486 u16 16) u80 80),Z1850,Z1850⟩,(R u124 Z3102 124)⟩,⟨⟨(R u1 Z195 1),(R Z5321 u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1204 24),(R Z6448 u64 64),(R u24 Z1204 24),(R u24 Z1204 24)⟩,Z2189,Z3575⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z5846 u42 42) u48 48),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1413,Z6640,Z1413,Z1413⟩,(R u49 Z2497 49),Z3995⟩,⟨⟨Z581,Z6108,Z581,Z581⟩,⟨(R u93 Z1591 93),(R (R Z7188 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u102 Z2779 102),(R Z4494 u48 48)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5014 u42 42),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1001 24),(R (R Z6332 u16 16) u80 80),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1867,Z7582,Z1867,Z1867⟩,(R (R Z3314 u120 120) u126 126)⟩,⟨⟨(R u102 Z288 102),(R Z5353 u84 84),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u56 (R u24 Z1220 24) 56),(R Z6530 u64 64),(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,Z2239,Z3635⟩,⟨⟨Z496,Z5988,Z496,Z496⟩,⟨(R u124 Z1446 124),(R Z6700 u64 64),(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u113 Z2521 113),(R Z4123 u14 14)⟩,⟨⟨(R Z616 u80 80),Z6154,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7354,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u56 (R u24 Z2859 24) 56),(R Z4746 u48 48)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5117 u14 14),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1095,Z6374,Z1095,Z1095⟩,⟨(R u103 (R Z2024 u101 101) 103),Z7833,(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,Z3357⟩,⟨⟨Z331,(R Z5449 u48 48),Z331,Z331⟩,⟨Z1335,Z6564,Z1335,Z1335⟩,(R u124 Z2285 124),Z3730⟩,⟨⟨Z524,Z6022,Z524,Z524⟩,⟨(R u93 Z1493 93),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2555 113),Z4213⟩,⟨⟨(R Z771 u80 80),Z6202,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u103 Z1796 103),(R (R Z7417 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z3018,Z4802⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4921 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z931 u84 84),Z6260,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1832,(R (R Z7464 u16 16) u80 80),Z1832,Z1832⟩,(R u124 Z3088 124)⟩,⟨⟨Z174,Z5248,Z174,Z174⟩,⟨Z1186,Z6420,Z1186,Z1186⟩,(R u109 Z2128 109),Z3491⟩,⟨⟨Z366,(R Z5667 u48 48),Z366,Z366⟩,⟨Z1391,Z6606,Z1391,Z1391⟩,Z2466,Z3881⟩,⟨⟨Z562,Z6078,Z562,Z562⟩,⟨(R u29 Z1557 29),Z7039,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2615 113),(R Z4350 u48 48)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4965,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z988,(R (R Z6308 u16 16) u80 80),Z988,Z988⟩,⟨Z1854,Z7495,Z1854,Z1854⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,⟨⟨(R Z268 u14 14),(R Z5328 u84 84),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u56 (R u24 Z1208 24) 56),Z6500,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,Z2209,Z3585⟩,⟨⟨(R u65 Z441 65),Z5960,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1418,(R Z6652 u64 64),Z1418,Z1418⟩,(R u113 Z2507 113),Z4006⟩,⟨⟨Z593,Z6116,Z593,Z593⟩,⟨(R u93 Z1595 93),(R (R Z7293 u16 16) u80 80),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u103 Z2829 103),(R Z4564 u42 42)⟩⟩,⟨⟨⟨Z88,(R (R Z5037 u42 42) u48 48),Z88,Z88⟩,⟨Z1005,(R (R Z6340 u16 16) u80 80),Z1005,Z1005⟩,⟨(R u102 Z1966 102),Z7706,(R u102 Z1966 102),(R u102 Z1966 102)⟩,Z3320⟩,⟨⟨(R u102 Z292 102),(R (R Z5368 u48 48) u84 84),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u93 Z1286 93),Z6538,(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2251,Z3642⟩,⟨⟨Z503,Z5996,Z503,Z503⟩,⟨(R u124 Z1455 124),Z6769,(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u49 Z2526 49),(R Z4134 u14 14)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6172,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1736 u42 42),(R (R Z7400 u16 16) u80 80),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u113 Z2939 113),(R Z4768 u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5143 u14 14) u48 48),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1111 24),Z6382,(R u24 Z1111 24),(R u24 Z1111 24)⟩,(R u103 (R Z2029 u101 101) 103),Z3378⟩,⟨⟨(R u103 Z336 103),(R Z5494 u48 48),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1352,Z6572,Z1352,Z1352⟩,(R u109 Z2318 109),Z3774⟩,⟨⟨Z539,Z6030,Z539,Z539⟩,⟨(R u93 Z1497 93),(R Z6838 u64 64),(R u93 Z1497 93),(R u93 Z1497 93)⟩,Z2575,(R Z4254 u84 84)⟩,⟨⟨Z776,Z6210,Z776,Z776⟩,⟨(R u103 Z1810 103),(R (R Z7437 u16 16) u80 80),(R u103 Z1810 103),(R u103 Z1810 103)⟩,(R u124 Z3031 124),Z4815⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4939 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z936,Z6270,Z936,Z936⟩,⟨Z1836,(R (R Z7472 u16 16) u80 80),Z1836,Z1836⟩,(R u124 Z3092 124)⟩,⟨⟨Z185,(R Z5292 u42 42),Z185,Z185⟩,⟨Z1193,Z6428,Z1193,Z1193⟩,Z2171,Z3498⟩,⟨⟨Z383,(R Z5701 u48 48),Z383,Z383⟩,⟨Z1400,Z6616,Z1400,Z1400⟩,(R (R Z2483 u80 80) u110 110),Z3975⟩,⟨⟨Z567,Z6086,Z567,Z567⟩,⟨(R u29 Z1567 29),Z7082,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R Z2652 u60 60),Z4381⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4979,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z993,(R (R Z6316 u16 16) u80 80),Z993,Z993⟩,⟨Z1859,Z7524,Z1859,Z1859⟩,Z3242⟩,⟨⟨Z276,(R (R Z5335 u48 48) u84 84),Z276,Z276⟩,⟨(R u24 Z1212 24),Z6508,(R u24 Z1212 24),(R u24 Z1212 24)⟩,Z2219,Z3613⟩,⟨⟨Z459,Z5968,Z459,Z459⟩,⟨Z1425,Z6664,Z1425,Z1425⟩,(R u113 Z2511 113),(R Z4032 u48 48)⟩,⟨⟨Z601,Z6132,Z601,Z601⟩,⟨(R Z1655 u80 80),(R (R Z7300 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u56 Z2841 56),(R Z4652 u42 42)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5068 u14 14) u48 48),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1009,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1009,Z1009⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u110 110),Z7742,(R (R u102 (R Z1974 u101 101) 102) u110 110),(R (R u102 (R Z1974 u101 101) 102) u110 110)⟩,Z3325⟩,⟨⟨Z308,(R Z5381 u84 84),Z308,Z308⟩,⟨Z1304,Z6546,Z1304,Z1304⟩,Z2270,Z3649⟩,⟨⟨Z509,Z6004,Z509,Z509⟩,⟨(R u93 Z1485 93),(R (R Z6780 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2531 49),(R (R Z4163 u14 14) u42 42)⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z6180,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u102 Z1756 102),(R (R Z7404 u16 16) u80 80),(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R u62 Z2964 62),(R Z4785 u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5156 u14 14),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1140,Z6390,Z1140,Z1140⟩,(R u103 (R u102 Z2060 102) 103),Z3413⟩,⟨⟨(R u103 Z344 103),(R Z5527 u48 48),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1356,Z6580,Z1356,Z1356⟩,(R u109 Z2324 109),Z3823⟩,⟨⟨Z545,(R (R Z6044 u16 16) u80 80),Z545,Z545⟩,⟨(R u29 Z1505 29),Z6848,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2579 49),(R Z4265 u84 84)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6228,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1820,(R (R Z7444 u16 16) u80 80),Z1820,Z1820⟩,Z3037,(R Z4833 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4946 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z959,Z6284,Z959,Z959⟩,⟨Z1846,(R (R (R Z7478 u16 16) u64 64) u80 80),Z1846,Z1846⟩,(R u124 Z3096 124)⟩,⟨⟨(R Z191 u84 84),(R Z5314 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1198 u88 88),Z6436,(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R Z2183 u110 110),Z3506⟩,⟨⟨(R Z401 u80 80),(R Z5768 u42 42),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1409,Z6630,Z1409,Z1409⟩,(R u49 Z2490 49),(R Z3988 u84 84)⟩,⟨⟨Z574,Z6096,Z574,Z574⟩,⟨(R u93 Z1581 93),Z7089,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2708 113),(R Z4403 u48 48)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4992,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z997,(R (R Z6324 u16 16) u80 80),Z997,Z997⟩,⟨Z1863,Z7533,Z1863,Z1863⟩,(R u124 Z3296 124)⟩,⟨⟨Z284,(R Z5342 u84 84),Z284,Z284⟩,⟨(R u56 (R u24 Z1216 24) 56),Z6518,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,Z2235,Z3619⟩,⟨⟨Z486,Z5976,Z486,Z486⟩,⟨Z1440,Z6676,Z1440,Z1440⟩,(R u113 Z2516 113),(R Z4058 u84 84)⟩,⟨⟨(R Z612 u80 80),Z6142,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7307,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u56 (R u24 Z2850 24) 56),(R Z4706 u48 48)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5095 u14 14) u42 42),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1051 29),Z6360,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u103 Z2010 103),Z7803,(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z3339⟩,⟨⟨(R Z325 u39 39),(R Z5426 u48 48),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1323,Z6556,Z1323,Z1323⟩,(R u124 Z2274 124),Z3724⟩,⟨⟨Z516,Z6014,Z516,Z516⟩,⟨(R u93 Z1489 93),(R (R Z6785 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2551 113),(R (R Z4172 u14 14) u48 48)⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z6194,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R Z1787 u39 39),(R (R Z7408 u16 16) u80 80),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u124 Z2986 124),(R (R Z4792 u42 42) u84 84)⟩⟩,⟨⟨⟨Z159,(R Z5193 u84 84),Z159,Z159⟩,⟨(R Z1145 u88 88),(R Z6398 u64 64),(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u102 Z2067 102),Z3434⟩,⟨⟨Z353,(R (R Z5567 u42 42) u48 48),Z353,Z353⟩,⟨Z1360,Z6590,Z1360,Z1360⟩,(R u109 Z2411 109),Z3855⟩,⟨⟨Z550,Z6058,Z550,Z550⟩,⟨(R u93 Z1528 93),(R Z6862 u64 64),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2590 49),(R Z4276 u84 84)⟩,⟨⟨Z894,Z6238,Z894,Z894⟩,⟨Z1824,(R (R Z7451 u16 16) u80 80),Z1824,Z1824⟩,(R u124 Z3079 124),(R Z4854 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4905 u14 14) u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z908,Z6254,Z908,Z908⟩,⟨Z1829,(R (R (R Z7460 u16 16) u64 64) u80 80),Z1829,Z1829⟩,(R u124 Z3085 124)⟩,⟨⟨Z166,(R Z5217 u48 48),Z166,Z166⟩,⟨(R u24 Z1155 24),Z6414,(R u24 Z1155 24),(R u24 Z1155 24)⟩,(R u109 Z2115 109),Z3465⟩,⟨⟨Z360,(R Z5646 u48 48),Z360,Z360⟩,⟨Z1381,(R Z6600 u64 64),Z1381,Z1381⟩,(R u109 (R u103 Z2422 103) 109),Z3874⟩,⟨⟨Z559,Z6070,Z559,Z559⟩,⟨(R u29 Z1554 29),Z6951,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2605 113),Z4316⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4956,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z984 u84 84),(R (R Z6298 u16 16) u80 80),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1851,(R (R (R Z7488 u16 16) u64 64) u80 80),Z1851,Z1851⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u65 Z221 65),(R (R Z5322 u48 48) u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z6494,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,Z2197,Z3578⟩,⟨⟨Z406,Z5954,Z406,Z406⟩,⟨Z1414,Z6644,Z1414,Z1414⟩,(R u49 Z2498 49),Z3996⟩,⟨⟨Z585,(R (R Z6110 u16 16) u80 80),Z585,Z585⟩,⟨(R u93 Z1592 93),(R (R Z7191 u16 16) u80 80),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R (R Z2782 u120 120) u126 126),(R Z4495 u48 48)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5015,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1002 24),(R (R Z6334 u16 16) u80 80),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1868,Z7614,Z1868,Z1868⟩,Z3317⟩,⟨⟨(R u102 Z289 102),(R Z5357 u84 84),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u56 (R u24 Z1221 24) 56),(R Z6532 u64 64),(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,Z2240,Z3637⟩,⟨⟨Z498,Z5990,Z498,Z498⟩,⟨(R u124 Z1449 124),Z6704,(R u124 Z1449 124),(R u124 Z1449 124)⟩,Z2522,(R (R Z4126 u14 14) u84 84)⟩,⟨⟨(R Z617 u80 80),Z6156,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1712,Z7356,Z1712,Z1712⟩,(R u49 Z2895 49),Z4750⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5122 u14 14) u48 48),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1102,Z6376,Z1102,Z1102⟩,(R u103 (R Z2025 u101 101) 103),Z3359⟩,⟨⟨Z332,(R Z5459 u48 48),Z332,Z332⟩,⟨Z1347,(R Z6566 u64 64),Z1347,Z1347⟩,(R u124 Z2287 124),Z3732⟩,⟨⟨Z525,Z6024,Z525,Z525⟩,⟨(R u93 Z1494 93),Z6829,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2556 113),Z4215⟩,⟨⟨(R Z772 u80 80),Z6204,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u103 Z1798 103),(R (R Z7418 u16 16) u80 80),(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R Z3023 u60 60),Z4803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4927,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z932 u84 84),Z6262,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1833,(R (R Z7466 u16 16) u80 80),Z1833,Z1833⟩,(R u124 Z3089 124)⟩,⟨⟨Z176,(R Z5253 u48 48),Z176,Z176⟩,⟨Z1187,Z6422,Z1187,Z1187⟩,Z2133,Z3493⟩,⟨⟨(R u24 Z369 24),Z5671,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1394,Z6608,Z1394,Z1394⟩,Z2467,Z3883⟩,⟨⟨Z563,Z6080,Z563,Z563⟩,⟨(R u29 Z1564 29),Z7054,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2616 113),(R Z4351 u48 48)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4968,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z990 24),(R (R Z6310 u16 16) u80 80),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1856,Z7516,Z1856,Z1856⟩,Z3211⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R Z5329 u84 84),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u24 Z1209 24),Z6502,(R u24 Z1209 24),(R u24 Z1209 24)⟩,(R (R Z2211 u41 41) u47 47),Z3589⟩,⟨⟨(R u65 Z446 65),Z5962,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1419,Z6656,Z1419,Z1419⟩,(R u113 Z2508 113),(R Z4022 u42 42)⟩,⟨⟨Z594,Z6118,Z594,Z594⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z7296 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u103 Z2832 103),Z4567⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5042 u48 48),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1006 24),(R (R Z6342 u16 16) u80 80),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u102 Z1969 102),(R Z7722 u64 64),(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z3321⟩,⟨⟨(R u102 Z293 102),(R (R Z5375 u42 42) u84 84),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u93 Z1292 93),Z6540,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R (R (R Z2263 u42 42) u48 48) u60 60),Z3644⟩,⟨⟨Z504,Z5998,Z504,Z504⟩,⟨(R u124 Z1458 124),Z6771,(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R u49 Z2528 49),(R Z4143 u14 14)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z6174 u16 16) u80 80),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z7401 u16 16) u80 80),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,Z2942,Z4769⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5150 u14 14) u42 42),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1114,Z6384,Z1114,Z1114⟩,Z2030,Z3382⟩,⟨⟨Z340,(R Z5502 u48 48),Z340,Z340⟩,⟨Z1353,Z6574,Z1353,Z1353⟩,(R u109 Z2320 109),Z3793⟩,⟨⟨Z541,Z6034,Z541,Z541⟩,⟨(R u93 Z1499 93),Z6839,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u49 Z2576 49),(R Z4258 u84 84)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6212,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1815,(R (R Z7438 u16 16) u80 80),Z1815,Z1815⟩,(R u124 Z3032 124),Z4816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4940 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z941,Z6272,Z941,Z941⟩,⟨Z1837,(R (R (R Z7473 u16 16) u64 64) u80 80),Z1837,Z1837⟩,(R u124 Z3093 124)⟩,⟨⟨(R Z188 u84 84),(R Z5298 u48 48),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1195 u88 88),Z6430,(R Z1195 u88 88),(R Z1195 u88 88)⟩,Z2176,Z3500⟩,⟨⟨Z386,(R Z5710 u42 42),Z386,Z386⟩,⟨Z1406,Z6620,Z1406,Z1406⟩,(R (R Z2484 u80 80) u110 110),(R Z3978 u14 14)⟩,⟨⟨Z568,Z6088,Z568,Z568⟩,⟨(R u29 Z1568 29),Z7084,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u124 Z2662 124),Z4382⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4980,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z994 24),(R (R Z6318 u16 16) u80 80),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1860,Z7527,Z1860,Z1860⟩,Z3260⟩,⟨⟨(R u102 Z277 102),(R Z5339 u84 84),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u24 Z1213 24),Z6510,(R u24 Z1213 24),(R u24 Z1213 24)⟩,Z2223,Z3614⟩,⟨⟨Z462,(R (R Z5970 u16 16) u80 80),Z462,Z462⟩,⟨Z1427,Z6666,Z1427,Z1427⟩,(R u113 Z2512 113),Z4047⟩,⟨⟨Z605,Z6134,Z605,Z605⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z7301 u16 16) u80 80),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u56 (R u24 Z2844 24) 56),(R (R Z4655 u42 42) u48 48)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5078 u14 14) u84 84),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1042,Z6350,Z1042,Z1042⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),Z7770,(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,Z3327⟩,⟨⟨Z321,(R (R Z5411 u48 48) u84 84),Z321,Z321⟩,⟨Z1307,Z6548,Z1307,Z1307⟩,(R u124 Z2271 124),Z3651⟩,⟨⟨Z510,Z6006,Z510,Z510⟩,⟨(R u93 Z1486 93),(R (R Z6782 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2532 49),(R Z4167 u14 14)⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z6182,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1762,(R (R Z7405 u16 16) u80 80),Z1762,Z1762⟩,(R (R Z2970 u42 42) u60 60),(R Z4787 u84 84)⟩⟩,⟨⟨⟨Z139,(R (R (R Z5173 u14 14) u42 42) u48 48),Z139,Z139⟩,⟨(R Z1142 u88 88),Z6392,(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u103 Z2061 103),Z3417⟩,⟨⟨(R u103 Z345 103),(R Z5537 u48 48),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1357,Z6584,Z1357,Z1357⟩,(R (R u109 (R Z2328 u101 101) 109) u110 110),Z3843⟩,⟨⟨Z546,Z6046,Z546,Z546⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6850,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R u49 Z2587 49),(R Z4270 u84 84)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6230 u64 64),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1821,(R (R Z7445 u16 16) u80 80),Z1821,Z1821⟩,Z3038,Z4839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4947 u48 48) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z960,Z6286,Z960,Z960⟩,⟨Z1847,(R (R Z7481 u16 16) u80 80),Z1847,Z1847⟩,(R u124 Z3097 124)⟩,⟨⟨(R Z192 u84 84),(R Z5315 u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1199 u88 88),Z6440,(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R Z2184 u110 110),Z3563⟩,⟨⟨(R Z402 u88 88),(R (R Z5769 u42 42) u48 48),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1410,Z6632,Z1410,Z1410⟩,(R u49 Z2492 49),Z3990⟩,⟨⟨Z575,(R Z6098 u64 64),Z575,Z575⟩,⟨(R u93 Z1582 93),Z7092,(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2734,(R Z4450 u48 48)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4997 u48 48),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z998,(R (R Z6326 u16 16) u80 80),Z998,Z998⟩,⟨Z1864,Z7546,Z1864,Z1864⟩,(R u124 Z3297 124)⟩,⟨⟨Z285,(R (R Z5345 u42 42) u84 84),Z285,Z285⟩,⟨(R u56 (R u24 Z1217 24) 56),Z6520,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,Z2236,Z3620⟩,⟨⟨Z488,Z5978,Z488,Z488⟩,⟨Z1442,Z6680,Z1442,Z1442⟩,(R u113 Z2517 113),Z4083⟩,⟨⟨(R Z613 u80 80),Z6144,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7310,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u56 Z2852 56),(R Z4707 u48 48)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5097 u14 14) u48 48),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1070 93),Z6362,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2013 103),Z7804,(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z3351⟩,⟨⟨Z328,Z5433,Z328,Z328⟩,⟨Z1327,Z6558,Z1327,Z1327⟩,(R u124 Z2278 124),Z3725⟩,⟨⟨Z518,Z6016,Z518,Z518⟩,⟨(R u93 Z1490 93),(R (R Z6787 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2552 113),(R Z4187 u14 14)⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),Z6196,(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R Z1788 u39 39),(R (R Z7409 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u124 Z2988 124),(R Z4793 u84 84)⟩⟩,⟨⟨⟨Z162,(R Z5194 u84 84),Z162,Z162⟩,⟨Z1146,Z6406,Z1146,Z1146⟩,(R u102 Z2069 102),Z3439⟩,⟨⟨Z354,Z5587,Z354,Z354⟩,⟨Z1368,Z6592,Z1368,Z1368⟩,(R u109 Z2412 109),Z3856⟩,⟨⟨Z551,Z6062,Z551,Z551⟩,⟨(R u93 Z1529 93),(R Z6873 u64 64),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u49 Z2591 49),(R Z4292 u84 84)⟩,⟨⟨Z904,Z6240,Z904,Z904⟩,⟨Z1825,(R (R (R Z7452 u16 16) u64 64) u80 80),Z1825,Z1825⟩,(R u124 Z3080 124),Z4862⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21753 ok21753)
