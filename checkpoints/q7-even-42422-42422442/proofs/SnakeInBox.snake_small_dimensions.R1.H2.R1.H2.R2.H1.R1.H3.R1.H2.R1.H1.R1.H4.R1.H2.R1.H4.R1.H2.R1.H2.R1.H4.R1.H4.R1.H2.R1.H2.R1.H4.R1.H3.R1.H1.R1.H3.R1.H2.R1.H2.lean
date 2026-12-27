import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s21948 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342711) (lf 90117) (lf 90117)) (node (lf 1071953480082866318) (lf 7896125283639350624284) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 16040845455) (lf 1062963871671484496) (lf 16040845455) (lf 16040845455)) (node (lf 17114718383) (lf 7969876242132420296752) (lf 17114718383) (lf 17114718383))) (node (node (lf 7453250302387237781643) (lf 1008913530458210348) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3825655861) (lf 9298167919530025418806) (lf 3825655861) (lf 3825655861)) (node (lf 135804250415255) (lf 8560181037701221892104) (lf 135804250415255) (lf 135804250415255)) (node (lf 113039213253971785714155574) (lf 9076870070726705397868) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 954862087049461892) (lf 1117010366271782998) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8523341855) (lf 1130517864806744072) (lf 8523341855) (lf 8523341855)) (node (lf 16980386013) (lf 7969786154746709934100) (lf 16980386013) (lf 16980386013)) (lf 1148555360443547838)) (node (node (lf 3825524773) (lf 109963242962996) (lf 3825524773) (lf 3825524773)) (node (lf 44535120453641) (lf 138000520839206) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676933) (lf 8707745998485074772004) (lf 15906676933) (lf 15906676933)) (lf 3260711))) (node (node (node (lf 1597587) (lf 12080930868) (lf 1597587) (lf 1597587)) (node (lf 12953460911) (lf 7379562415175108132908) (lf 12953460911) (lf 12953460911)) (node (lf 15101206729) (lf 1130538761970434152) (lf 15101206729) (lf 15101206729)) (node (lf 7315529777) (lf 8781713125362212110384) (lf 7315529777) (lf 7315529777))) (node (node (lf 1215988393071165446) (lf 1144009973803499566) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 136352328261812) (lf 9150593972437638709312) (lf 136352328261812) (lf 136352328261812)) (node (lf 66526963769431) (lf 6493920523659648335884) (lf 66526963769431) (lf 66526963769431)) (lf 9372063017957968363734)) (node (node (lf 963870386419851410) (lf 86871887822876) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12953575601) (lf 137998104838156) (lf 12953575601) (lf 12953575601)) (node (lf 15101321375) (lf 7969732112650693017622) (lf 15101321375) (lf 15101321375)) (lf 1024097)) (node (node (lf 7046897713) (lf 109964048269376) (lf 7046897713) (lf 7046897713)) (node (lf 128106595147973) (lf 135250333057062) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 8560262117887677497380) (lf 15638257863) (lf 15638257863)) (lf 3473723))) (node (node (node (lf 13221568645) (lf 16913031292) (lf 13221568645) (lf 13221568645)) (node (lf 64324987297813) (lf 8264952088618760306734) (lf 64324987297813) (lf 64324987297813)) (node (lf 48933972254741) (lf 8560027915313891016712) (lf 48933972254741) (lf 48933972254741)) (node (lf 66528305913909) (lf 9003074058645175894072) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 11879440521) (lf 1116992774085738550) (lf 11879440521) (lf 11879440521)) (node (lf 1400987) (lf 9298276018015710412876) (lf 1400987) (lf 1400987)) (node (lf 1008925627905638600) (lf 7674728317161321299980) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 136905775456441)) (node (node (lf 1302559) (lf 100066161770526) (lf 1302559) (lf 1302559)) (node (lf 97926681115941660810297348) (lf 1071941932995690510) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843877) (lf 792723697592221732) (lf 843877) (lf 843877)) (lf 3326211)) (node (node (lf 90673421238059478307651620) (lf 123158993305676) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128107668906121) (lf 1098975076504469552) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449976939) (lf 1107982273275625510) (lf 7449976939) (lf 7449976939)) (lf 3260743))) (node (node (node (lf 2617434119) (lf 918823944785068062) (lf 2617434119) (lf 2617434119)) (node (lf 9002857885867424645268) (lf 7822338320538517733428) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8117540287063797563540) (lf 9002803816279254106120) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104664461525) (lf 7969930297422576746566) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1543675923) (lf 954875282128011340) (lf 1543675923) (lf 1543675923)) (node (lf 12685058221) (lf 698139315229851656) (lf 12685058221) (lf 12685058221)) (node (lf 2056403) (lf 8781587005880947834894) (lf 2056403) (lf 2056403)) (lf 2056427)) (node (node (lf 1400995) (lf 123156845821996) (lf 1400995) (lf 1400995)) (node (lf 98531217821732469624815622) (lf 137999715450916) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925315) (lf 8560081973902582349860) (lf 1925315) (lf 1925315)) (lf 3326229)) (node (node (lf 8707709974640019669132) (lf 138555109113976) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886871749) (lf 1130531062973005892) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307497500845) (lf 1098997064119549990) (lf 130307497500845) (lf 130307497500845)) (lf 3195235)))) (node (node (node (node (lf 1106053) (lf 3375485) (lf 1106053) (lf 1106053)) (node (lf 1450033) (lf 9150593952646429409308) (lf 1450033) (lf 1450033)) (node (lf 1071978771065159822) (lf 1130537660848177232) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7449976913) (lf 7674737344151785357360) (lf 7449976913) (lf 7449976913))) (node (node (lf 11610988683) (lf 1144021519279570988) (lf 11610988683) (lf 11610988683)) (node (lf 8120639543) (lf 7822320312737077985344) (lf 8120639543) (lf 8120639543)) (node (lf 135804116066455) (lf 8560226073697495678984) (lf 135804116066455) (lf 135804116066455)) (lf 136905775538359)) (node (node (lf 30238650327059) (lf 1117015863829921888) (lf 30238650327059) (lf 30238650327059)) (node (lf 17114341567) (lf 1130531058946473992) (lf 17114341567) (lf 17114341567)) (node (lf 14832803997) (lf 7305793440084505690132) (lf 14832803997) (lf 14832803997)) (lf 1040509)) (node (node (lf 3288653833) (lf 123157382692916) (lf 3288653833) (lf 3288653833)) (node (lf 48933703852101) (lf 108862053597222) (lf 48933703852101) (lf 48933703852101)) (node (lf 15369543845) (lf 7674737337554715590692) (lf 15369543845) (lf 15369543845)) (lf 3375405))) (node (node (node (lf 1409359877) (lf 13087801408) (lf 1409359877) (lf 1409359877)) (node (lf 3691421747) (lf 8265006130714777223212) (lf 3691421747) (lf 3691421747)) (node (lf 14027432137) (lf 1130537662727225452) (lf 14027432137) (lf 14027432137)) (node (lf 663601) (lf 8707746009480191049784) (lf 663601) (lf 663601))) (node (node (lf 1171591) (lf 1008913530995081268) (lf 1171591) (lf 1171591)) (node (lf 1564861) (lf 9372062987713613070400) (lf 1564861) (lf 1564861)) (node (lf 12691900403601495457864) (lf 6789140486433576091660) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 8121147509)) (node (node (lf 237595) (lf 100066027552796) (lf 237595) (lf 237595)) (node (lf 12953526449) (lf 936833944040112140) (lf 12953526449) (lf 12953526449)) (node (lf 2089183) (lf 936831191234166806) (lf 2089183) (lf 2089183)) (lf 991297)) (node (node (lf 3154485291) (lf 123158187999296) (lf 3154485291) (lf 3154485291)) (node (lf 128107668906183) (lf 1130511270421233712) (lf 128107668906183) (lf 128107668906183)) (node (lf 1908841) (lf 8781695104366632828964) (lf 1908841) (lf 1908841)) (lf 3408193))) (node (node (node (lf 11074183301) (lf 783715955829489692) (lf 11074183301) (lf 11074183301)) (node (lf 101716973740181) (lf 8265105211006091182126) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311307530437) (lf 828737101985267720) (lf 119311307530437) (lf 119311307530437)) (node (lf 112434676557187077582258228) (lf 7969885260326791331908) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1155209) (lf 900827140743299136) (lf 1155209) (lf 1155209)) (node (lf 1548349) (lf 9298167936022699835476) (lf 1548349) (lf 1548349)) (node (lf 1117015867454554312) (lf 6051207674188580175886) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 136905641107641)) (node (node (lf 8191210140077751713934) (lf 123155906297886) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 112713432342661) (lf 792718756500865044) (lf 112713432342661) (lf 112713432342661)) (node (lf 843811) (lf 936838887815561252) (lf 843811) (lf 843811)) (lf 3178761)) (node (node (lf 97318390292645) (lf 117661971955796) (lf 97318390292645) (lf 97318390292645)) (node (lf 8560262142083443769480) (lf 1044936279022436408) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943787) (lf 1044936275599491110) (lf 16040943787) (lf 16040943787)) (lf 3178833))) (node (node (node (lf 10134560903) (lf 1116999920575774750) (lf 10134560903) (lf 10134560903)) (node (lf 65424767508503) (lf 9298113875234985246772) (lf 65424767508503) (lf 65424767508503)) (node (lf 9003002018649834291348) (lf 8560117987306438590472) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9298276040563618513076) (lf 9076861042636729712710) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 7748434236364146507923) (lf 1117004870861127756) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16980091053) (lf 738675560167014408) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956932425629850) (lf 6493992585651732906004) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 139104664527069)) (node (node (lf 3020201989) (lf 98967723868206) (lf 3020201989) (lf 3020201989)) (node (lf 13490512007) (lf 882795697320525860) (lf 13490512007) (lf 13490512007)) (node (lf 1876069) (lf 9076590807967389319204) (lf 1876069) (lf 1876069)) (lf 3375389)) (node (node (lf 26941189316623) (lf 9150296715071022415900) (lf 26941189316623) (lf 26941189316623)) (node (lf 130305886822541) (lf 1130534361507938372) (lf 130305886822541) (lf 130305886822541)) (node (lf 1067481769849749676) (lf 1108019656671526950) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3285391)))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 1597573) (lf 1597573)) (node (lf 401455) (lf 7896026205547059920926) (lf 401455) (lf 401455)) (node (lf 53331750395977) (lf 1062968269717995608) (lf 53331750395977) (lf 53331750395977)) (node (lf 909393) (lf 8560226095687728234544) (lf 909393) (lf 909393))) (node (node (lf 11611119757) (lf 918829992434565166) (lf 11611119757) (lf 11611119757)) (node (lf 106115288719541) (lf 7896125303430559924288) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076770979996205891734) (lf 8560262102494514708488) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 136905775440087)) (node (node (lf 10256777044238822162438) (lf 1144037461594194016) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12819226783) (lf 1130534357481406472) (lf 12819226783) (lf 12819226783)) (node (lf 6510338135) (lf 8560262109091584475156) (lf 6510338135) (lf 6510338135)) (lf 8523817057)) (node (node (lf 7046750217) (lf 105565330604086) (lf 7046750217) (lf 7046750217)) (node (lf 48933166948361) (lf 118757658394662) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274535) (lf 9002902910864219226148) (lf 7047274535) (lf 7047274535)) (lf 3408175))) (node (node (node (lf 2483134469) (lf 14228676692) (lf 2483134469) (lf 2483134469)) (node (lf 16308920467) (lf 8265060173910305767468) (lf 16308920467) (lf 16308920467)) (node (lf 16309199059) (lf 7305577260705321746440) (lf 16309199059) (lf 16309199059)) (node (lf 16443662547) (lf 9002902921859335503928) (lf 16443662547) (lf 16443662547))) (node (node (lf 10671480971) (lf 864791194952532022) (lf 10671480971) (lf 10671480971)) (node (lf 2056381) (lf 7896161336625625464904) (lf 2056381) (lf 2056381)) (node (lf 136903762043093) (lf 7969732107153134878732) (lf 136903762043093) (lf 136903762043093)) (lf 66528440164409)) (node (node (lf 1269907) (lf 117658213859356) (lf 1269907) (lf 1269907)) (node (lf 1614019) (lf 1062934733606715404) (lf 1614019) (lf 1614019)) (node (lf 6510288977) (lf 6789194535126662774806) (lf 6510288977) (lf 6510288977)) (lf 3187075)) (node (node (lf 8633859947400709554314) (lf 116561655005256) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107132035269) (lf 1130517867491098672) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835899593) (lf 9076897052742051069988) (lf 136904835899593) (lf 136904835899593)) (lf 3195205))) (node (node (node (lf 1105927) (lf 954870333855924252) (lf 1105927) (lf 1105927)) (node (lf 134702591025317) (lf 7822239241346715402292) (lf 134702591025317) (lf 134702591025317)) (node (lf 134705007239381) (lf 1062924286098194440) (lf 134705007239381) (lf 134705007239381)) (node (lf 136905641320629) (lf 8707800059272789360708) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1712269) (lf 1008911880586788928) (lf 1712269) (lf 1712269)) (node (lf 4094074925) (lf 9298276029010826690656) (lf 4094074925) (lf 4094074925)) (node (lf 1810635) (lf 7231862345302922264590) (lf 1810635) (lf 1810635)) (lf 1121531563521802424)) (node (node (lf 1843359) (lf 95669054717996) (lf 1843359) (lf 1843359)) (node (lf 8412670172896167502018) (lf 1130531059751780372) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990885) (lf 1071946878649942052) (lf 1990885) (lf 1990885)) (lf 3326217)) (node (node (lf 130304007577765) (lf 139652204838996) (lf 130304007577765) (lf 130304007577765)) (node (lf 1663115) (lf 1071957876786708536) (lf 1663115) (lf 1663115)) (node (lf 8389501005) (lf 1098986069003108390) (lf 8389501005) (lf 8389501005)) (lf 3211609))) (node (node (node (lf 13355901063) (lf 783720904101576748) (lf 13355901063) (lf 13355901063)) (node (lf 101717107957911) (lf 9372080995515052818484) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426915254295) (lf 7674728314962298044424) (lf 65426915254295) (lf 65426915254295)) (node (lf 69827109511255) (lf 8707908152260916215888) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 46732801187861) (lf 1008922875703066708) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362592303) (lf 1130500272620437512) (lf 4362592303) (lf 4362592303)) (node (lf 8389402717) (lf 7674584206371291693076) (lf 8389402717) (lf 8389402717)) (lf 1139548161054572732)) (node (node (lf 125906229436549) (lf 116559910174766) (lf 125906229436549) (lf 125906229436549)) (node (lf 8486466154191170060422) (lf 1130517866685792292) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564549) (lf 7969822192339821985828) (lf 7852564549) (lf 7852564549)) (lf 3490077)) (node (node (lf 61026049777679) (lf 7896026204447548293148) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132620) (lf 1044943975603830854) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1957999) (lf 7969822198936891752496) (lf 1957999) (lf 1957999)) (lf 3277173)))) (node (node (node (node (lf 1597575) (lf 13087522846) (lf 1597575) (lf 1597575)) (node (lf 4362477613) (lf 8264925065921484406828) (lf 4362477613) (lf 4362477613)) (node (lf 1513262256791060552) (lf 1130533264412213352) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 7315726417) (lf 8560262124484747264048) (lf 7315726417) (lf 7315726417))) (node (node (lf 7527046286980775231620) (lf 1008913530592428078) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105565532897460) (lf 9371900858127027437632) (lf 105565532897460) (lf 105565532897460)) (node (lf 53332287348821) (lf 9076842994153359736840) (lf 53332287348821) (lf 53332287348821)) (lf 140204310421687)) (node (node (lf 118208171532423) (lf 1144050655733727352) (lf 118208171532423) (lf 118208171532423)) (node (lf 1581121) (lf 1130538755527983112) (lf 1581121) (lf 1581121)) (node (lf 8523603999) (lf 6789140491931134230550) (lf 8523603999) (lf 8523603999)) (lf 8523620417)) (node (node (lf 3825508361) (lf 123157516910646) (lf 3825508361) (lf 3825508361)) (node (lf 57729796874249) (lf 138004547862566) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798631) (lf 8707800041680603316260) (lf 7986798631) (lf 7986798631)) (lf 3408183))) (node (node (node (lf 4630814725) (lf 15033983072) (lf 4630814725) (lf 4630814725)) (node (lf 64324987412517) (lf 9150593961442522431532) (lf 64324987412517) (lf 64324987412517)) (node (lf 16309182611) (lf 6493992579054663139336) (lf 16309182611) (lf 16309182611)) (node (lf 9224480056519836713138) (lf 9002947957855609290808) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9597722761) (lf 963870381587324982) (lf 9597722761) (lf 9597722761)) (node (lf 2056383) (lf 9298113888429124780108) (lf 2056383) (lf 2056383)) (node (lf 123709622493385) (lf 8707655913298387664908) (lf 123709622493385) (lf 123709622493385)) (lf 136905775554793)) (node (node (lf 10478164998020038606860) (lf 139648446742556) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1613893) (lf 1130517865209397262) (lf 1613893) (lf 1613893)) (node (lf 15101305049) (lf 8560226081394077073430) (lf 15101305049) (lf 15101305049)) (lf 3260675)) (node (node (lf 59926672416805) (lf 138551887888456) (lf 59926672416805) (lf 59926672416805)) (node (lf 128106595131529) (lf 1062946279485440048) (lf 128106595131529) (lf 128106595131529)) (node (lf 1117020816129425608) (lf 972874282441244710) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3342661))) (node (node (node (lf 4764803079) (lf 1144021518205829148) (lf 4764803079) (lf 4764803079)) (node (lf 9002857885867424759972) (lf 7822284277342989189172) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704738771093) (lf 7305703361494888349704) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104933028053) (lf 8707836088069808390212) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14027202697) (lf 1144021520621748288) (lf 14027202697) (lf 14027202697)) (node (lf 12953559221) (lf 698134917183275016) (lf 12953559221) (lf 12953559221)) (node (lf 1827019) (lf 8560027918612425900046) (lf 1827019) (lf 1827019)) (lf 1040507)) (node (node (lf 1843393) (lf 109962706092076) (lf 1843393) (lf 1843393)) (node (lf 8412670172895966150788) (lf 792718756635082774) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990887) (lf 7231916400593078714404) (lf 1990887) (lf 1990887)) (lf 3211535)) (node (node (lf 6936768500368374268044) (lf 139652339056726) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928820162573) (lf 1130517868833275972) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127639725) (lf 1071971067906097190) (lf 139104127639725) (lf 139104127639725)) (lf 3375457))) (node (node (node (lf 13490004101) (lf 864785697394393132) (lf 13490004101) (lf 13490004101)) (node (lf 1107989974287311026) (lf 9150548930943806783542) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 119311441748119) (lf 9002893888271801679880) (lf 119311441748119) (lf 119311441748119)) (node (lf 113039213253971786519593046) (lf 9076861048134287851600) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 117110136348821) (lf 1135023667417153620) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228309023) (lf 1130511267736879112) (lf 4228309023) (lf 4228309023)) (node (lf 6241755165) (lf 792714901499199508) (lf 6241755165) (lf 6241755165)) (lf 8523800687)) (node (node (lf 1026919682161262724) (lf 138550143057966) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729259987013) (lf 1062939682415673380) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443580645) (lf 7305793448880598712356) (lf 16443580645) (lf 16443580645)) (lf 3440927)) (node (node (lf 131403519221903) (lf 7896071240443822080028) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040730823) (lf 1130537660177088582) (lf 16040730823) (lf 16040730823)) (node (lf 16040943791) (lf 9002839867066505691184) (lf 16040943791) (lf 16040943791)) (lf 3211639))))) (node (node (node (node (node (lf 155653) (lf 3449251) (lf 155653) (lf 155653)) (node (lf 8781505959783715651726) (lf 8265060165114212745244) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1071978771065159878) (lf 1130533262801600592) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1144045712696983726) (lf 8560172052492199690288) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1155085) (lf 1116987276527599660) (lf 1155085) (lf 1155085)) (node (lf 66524279136309) (lf 9371954895824997842998) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804116164807) (lf 8707754990291166740488) (lf 135804116164807) (lf 135804116164807)) (node (lf 113039213249465437307715638) (lf 9076897092324469669996) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 7822230220957683957892) (lf 1135024764781297750) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953575607) (lf 972862740790706184) (lf 12953575607) (lf 12953575607)) (node (lf 15101304989) (lf 8560081965106489327636) (lf 15101304989) (lf 15101304989)) (lf 1148555359906676926)) (node (node (lf 2617548809) (lf 112162266251316) (lf 2617548809) (lf 2617548809)) (node (lf 57730333745223) (lf 101165472088102) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676901) (lf 8781532974780047196196) (lf 15906676901) (lf 15906676901)) (lf 3309863))) (node (node (node (lf 7158066364012550996100) (lf 12215148598) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12953460909) (lf 7527136367765052981292) (lf 12953460909) (lf 12953460909)) (node (lf 1712329) (lf 1071986464089030764) (lf 1712329) (lf 1712329)) (node (lf 860241) (lf 9076861030542101807152) (lf 860241) (lf 860241))) (node (node (lf 1215997189164187654) (lf 819754099167117364) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 499755) (lf 9298167925027583557696) (lf 499755) (lf 499755)) (node (lf 53332287332425) (lf 6051207673089068548108) (lf 53332287332425) (lf 53332287332425)) (lf 9372063017957968363702)) (node (node (lf 963870385950048390) (lf 94568469331996) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 106115557171377) (lf 792718755963994124) (lf 106115557171377) (lf 106115557171377)) (node (lf 1827031) (lf 8560027923010472411158) (lf 1827031) (lf 1827031)) (lf 1024065)) (node (node (lf 7046832137) (lf 112163071557696) (lf 7046832137) (lf 7046832137)) (node (lf 110514274869385) (lf 828759098861748272) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577847527) (lf 8707836070477622345764) (lf 16577847527) (lf 16577847527)) (lf 3506491))) (node (node (node (lf 10000375941) (lf 17046986878) (lf 10000375941) (lf 10000375941)) (node (lf 93089501971846011145191444) (lf 7896026214343152943150) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327403610133) (lf 8707601867903835865096) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727329169461) (lf 9076861034940148318264) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1450127) (lf 1135007172595253302) (lf 1450127) (lf 1450127)) (node (lf 2056363) (lf 9372062994310682837068) (lf 2056363) (lf 2056363)) (node (lf 1117015867454570708) (lf 8707745985290935238668) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 136905775325369)) (node (node (lf 10551816850382935736334) (lf 105563719991326) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 97926681115943859833552900) (lf 1130534357884059662) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942181) (lf 828752495148056612) (lf 942181) (lf 942181)) (lf 3350935)) (node (node (lf 90673421184014633310388236) (lf 136353133035596) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8560262142083443769540) (lf 1107982275759226928) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040960235) (lf 882806686598234150) (lf 16040960235) (lf 16040960235)) (lf 3293511))) (node (node (node (lf 4764917767) (lf 954852741804097566) (lf 4764917767) (lf 4764917767)) (node (lf 1499191) (lf 8265060178308352278580) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406036) (lf 7231952413996934955016) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664461493) (lf 8560226107782356140102) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10134659219) (lf 963882483530252364) (lf 10134659219) (lf 10134659219)) (node (lf 12685058205) (lf 1130484879457419272) (lf 12685058205) (lf 12685058205)) (node (lf 1728667) (lf 9076861011850404134926) (lf 1728667) (lf 1728667)) (lf 2072701)) (node (node (lf 1466531) (lf 136350985551916) (lf 1466531) (lf 1466531)) (node (lf 12027736550504384708614) (lf 792723704772952100) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925283) (lf 8707655926492527198244) (lf 1925283) (lf 1925283)) (lf 3211543)) (node (node (lf 8707709976289488437388) (lf 139654620758136) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323589) (lf 1062957274601717828) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127393965) (lf 1062977062656868390) (lf 139104127393965) (lf 139104127393965)) (lf 3260771)))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 1138821) (lf 1138821)) (node (lf 3288719405) (lf 9298167905236374257692) (lf 3288719405) (lf 3288719405)) (node (lf 1071978771065127054) (lf 1130538760359821392) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 7449976881) (lf 8560181059691454447664) (lf 7449976881) (lf 7449976881))) (node (node (lf 13758472331) (lf 810743601377476654) (lf 13758472331) (lf 13758472331)) (node (lf 4362543157) (lf 8265042170506912530496) (lf 4362543157) (lf 4362543157)) (node (lf 9076798002144061571270) (lf 8707800026287440527368) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 140204444672231)) (node (node (lf 47830836371475) (lf 1117015865977405536) (lf 47830836371475) (lf 47830836371475)) (node (lf 12819292335) (lf 1062934733338279944) (lf 12819292335) (lf 12819292335)) (node (lf 16980353229) (lf 7674728321559367811092) (lf 16980353229) (lf 16980353229)) (lf 8523849825)) (node (node (lf 7046832167) (lf 136351522422836) (lf 7046832167) (lf 7046832167)) (node (lf 57729796874309) (lf 138001997414438) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892455) (lf 7969885242734605287460) (lf 1892455) (lf 1892455)) (lf 3391789))) (node (node (node (lf 2483101701) (lf 13422362659) (lf 2483101701) (lf 2483101701)) (node (lf 12282405043) (lf 9371810775139363586092) (lf 12282405043) (lf 12282405043)) (node (lf 15101206733) (lf 1099009161364930670) (lf 15101206733) (lf 15101206733)) (node (lf 1990771) (lf 9002893914660080746552) (lf 1990771) (lf 1990771))) (node (node (lf 11745353871) (lf 1116991674574110772) (lf 11745353871) (lf 11745353871)) (node (lf 1548467) (lf 9372081002112122585152) (lf 1548467) (lf 1548467)) (node (lf 12691900407449987498056) (lf 7231862344203410636812) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 66528440393817)) (node (node (lf 253979) (lf 105563585773596) (lf 253979) (lf 253979)) (node (lf 869299194305118384) (lf 1130517865075179532) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1826975) (lf 1044917583901671446) (lf 1826975) (lf 1826975)) (lf 8120967233)) (node (node (lf 11745468587) (lf 136352327729216) (lf 11745468587) (lf 11745468587)) (node (lf 119310502125705) (lf 891809493645049904) (lf 119310502125705) (lf 119310502125705)) (node (lf 991337) (lf 9076843009546522525732) (lf 991337) (lf 991337)) (lf 3473729))) (node (node (node (lf 13221666949) (lf 819744752848519196) (lf 13221666949) (lf 13221666949)) (node (lf 103916265447589) (lf 9150593962542034059310) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704738771155) (lf 936823494652772360) (lf 134704738771155) (lf 134704738771155)) (node (lf 112434528969722038816768052) (lf 8560181070686570725444) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 11879424137) (lf 918839888039215168) (lf 11879424137) (lf 11879424137)) (node (lf 4362575925) (lf 9298276023513268551766) (lf 4362575925) (lf 4362575925)) (node (lf 761931) (lf 738668406764765198) (lf 761931) (lf 761931)) (lf 136904835801273)) (node (node (lf 1302685) (lf 136350046027806) (lf 1302685) (lf 1302685)) (node (lf 125907571875973) (lf 1130512368053829652) (lf 125907571875973) (lf 125907571875973)) (node (lf 106994141370981130044981282) (lf 972867685371396132) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211529)) (node (node (lf 130304007577771) (lf 123159530176596) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560262142083443753096) (lf 1130531062167699512) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9224444023324234301610) (lf 1062950674377408550) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539285))) (node (node (node (lf 13355786375) (lf 1134996726899245086) (lf 13355786375) (lf 13355786375)) (node (lf 65424633159703) (lf 9371900851529957670964) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761367) (lf 8707691939896383438856) (lf 1761367) (lf 1761367)) (node (lf 9150688575524852891828) (lf 8560262142076933308496) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1220629) (lf 1135019267223158860) (lf 1220629) (lf 1220629)) (node (lf 16980091037) (lf 85221278269448) (lf 16980091037) (lf 16980091037)) (node (lf 1810525) (lf 6789140490831622602772) (lf 1810525) (lf 1810525)) (lf 139104664527037)) (node (node (lf 99517413499013) (lf 100067235512366) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503909063) (lf 891802896575283236) (lf 15503909063) (lf 15503909063)) (node (lf 7047258181) (lf 7231952429390097743908) (lf 7047258181) (lf 7047258181)) (lf 3391773)) (node (node (lf 61026184060967) (lf 8264916049926136627228) (lf 61026184060967) (lf 61026184060967)) (node (lf 8707854109071898132676) (lf 1130517868967493702) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135037413930401964) (lf 7231952435987167510576) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3482023)))) (node (node (node (node (lf 1138823) (lf 3506559) (lf 1138823) (lf 1138823)) (node (lf 4362477615) (lf 8265006123018195828766) (lf 4362477615) (lf 4362477615)) (node (lf 5436448841) (lf 1130533263338471512) (lf 5436448841) (lf 5436448841)) (node (lf 909361) (lf 8707800048277673082928) (lf 909361) (lf 909361))) (node (node (lf 13758603405) (lf 954858789453594670) (lf 13758603405) (lf 13758603405)) (node (lf 136901614297269) (lf 8265060184905422045248) (lf 136901614297269) (lf 136901614297269)) (node (lf 9076798002144061472918) (lf 8707836055084459556872) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 136905775440055)) (node (node (lf 100615985488019) (lf 1144037463741677664) (lf 100615985488019) (lf 100615985488019)) (node (lf 17114325167) (lf 1098963530357309448) (lf 17114325167) (lf 17114325167)) (node (lf 6510338079) (lf 9076861015148939018260) (lf 6510338079) (lf 6510338079)) (lf 8523817025)) (node (node (lf 3825606693) (lf 112162400469046) (lf 3825606693) (lf 3825606693)) (node (lf 57729259970569) (lf 127553751547942) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927751) (lf 9076689887159191650340) (lf 7449927751) (lf 7449927751)) (lf 3457327))) (node (node (node (lf 4630618117) (lf 14362632278) (lf 4630618117) (lf 4630618117)) (node (lf 8929043885775664726162) (lf 9298077842039919706156) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14295916691) (lf 7674512142180183867400) (lf 14295916691) (lf 14295916691)) (node (lf 16577880275) (lf 7969930289725995352120) (lf 16577880275) (lf 16577880275))) (node (node (lf 10671480967) (lf 918834390481076278) (lf 10671480967) (lf 10671480967)) (node (lf 1564851) (lf 8265096218100487585864) (lf 1564851) (lf 1564851)) (node (lf 123709622509769) (lf 8560027917512914272268) (lf 123709622509769) (lf 123709622509769)) (lf 8121131065)) (node (node (lf 1269899) (lf 123155772080156) (lf 1269899) (lf 1269899)) (node (lf 1630403) (lf 1130533258238197772) (lf 1630403) (lf 1630403)) (node (lf 12986944728738600517712) (lf 8560081966206000955414) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3195139)) (node (node (lf 1417261) (lf 117661166649416) (lf 1417261) (lf 1417261)) (node (lf 114912455598217) (lf 972874286937866288) (lf 114912455598217) (lf 114912455598217)) (node (lf 1117020816129425608) (lf 828759092217905190) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3227973))) (node (node (node (lf 1006706695) (lf 1008895937198424092) (lf 1006706695) (lf 1006706695)) (node (lf 134702591025301) (lf 9297978767246163886132) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510599237781) (lf 1098953083654029320) (lf 121510599237781) (lf 121510599237781)) (node (lf 139104664576213) (lf 8781587035567761784900) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14027202701) (lf 1116998271643877440) (lf 14027202701) (lf 14027202701)) (node (lf 4094074909) (lf 9372063005305799114848) (lf 4094074909) (lf 4094074909)) (node (lf 2056413) (lf 7305649321597894688782) (lf 2056413) (lf 2056413)) (lf 1121531562716496056)) (node (node (lf 1581213) (lf 98967589650476) (lf 1581213) (lf 1581213)) (node (lf 7822338331541218279556) (lf 1062934734143586324) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876163) (lf 1098968476816818212) (lf 1876163) (lf 1876163)) (lf 3195149)) (node (node (lf 130304812916909) (lf 123159664394326) (lf 130304812916909) (lf 130304812916909)) (node (lf 1679437) (lf 891820488761327684) (lf 1679437) (lf 1679437)) (node (lf 8389500973) (lf 1098987168514752550) (lf 8389500973) (lf 8389500973)) (lf 3277145))) (node (node (node (lf 891795199122014343) (lf 878297596391964716) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 105015777091735) (lf 7896071254737473241142) (lf 105015777091735) (lf 105015777091735)) (node (lf 65426780905495) (lf 7969876220142187741192) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827109511223) (lf 8781695128555888640080) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10182981059645083369476) (lf 1008922877850550356) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4362592287) (lf 828747552714588168) (lf 4362592287) (lf 4362592287)) (node (lf 6510321693) (lf 8560027921910960783380) (lf 6510321693) (lf 6510321693)) (lf 1139548160517701820)) (node (node (lf 810742502000967812) (lf 117659421818926) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1646665) (lf 972867689868099620) (lf 1646665) (lf 1646665)) (node (lf 7852564517) (lf 8560118002699601379364) (lf 7852564517) (lf 7852564517)) (lf 3522845)) (node (node (lf 91277957943850287122169894) (lf 8264961085922410414108) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854107422429315212) (lf 1130531063107223622) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735087) (lf 8560118009296671146032) (lf 8523735087) (lf 8523735087)) (lf 3309941)))) (node (node (node (node (lf 1204363) (lf 11544059948) (lf 1204363) (lf 1204363)) (node (lf 532529) (lf 7084360466799689891884) (lf 532529) (lf 532529)) (node (lf 14027432137) (lf 1130534363923857512) (lf 14027432137) (lf 14027432137)) (node (lf 7315726385) (lf 9002983982254581809200) (lf 7315726385) (lf 7315726385))) (node (node (lf 1171471) (lf 1116988376039227438) (lf 1171471) (lf 1171471)) (node (lf 1116998273120780468) (lf 9150548936441364922432) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 48934106603593) (lf 9076861008551869251592) (lf 48934106603593) (lf 48934106603593)) (lf 140204310323415)) (node (node (lf 118209782210711) (lf 1144050657881211000) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362543153) (lf 666609718919331852) (lf 4362543153) (lf 4362543153)) (node (lf 15101321431) (lf 7231862349700968775702) (lf 15101321431) (lf 15101321431)) (lf 1024121)) (node (node (lf 7046897701) (lf 136351656640566) (lf 7046897701) (lf 7046897701)) (node (lf 57730333745161) (lf 130852286480422) (lf 57730333745161) (lf 57730333745161)) (node (lf 6912794663) (lf 8781587017975575740452) (lf 6912794663) (lf 6912794663)) (lf 3424567))) (node (node (node (lf 9463472261) (lf 16644333688) (lf 9463472261) (lf 9463472261)) (node (lf 64324987412501) (lf 9298167914032467279916) (lf 64324987412501) (lf 64324987412501)) (node (lf 8929188018558074372242) (lf 6789140484234552836104) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2007157) (lf 8707836081472738623544) (lf 2007157) (lf 2007157))) (node (node (lf 1171597) (lf 963877534855512118) (lf 1171597) (lf 1171597)) (node (lf 1466539) (lf 9298122895628379537484) (lf 1466539) (lf 1466539)) (node (lf 136904298930389) (lf 9002803818478277361676) (lf 136904298930389) (lf 136904298930389)) (lf 136905775554777)) (node (node (lf 85837127663780156267462668) (lf 94568603549726) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 46734412161093) (lf 1130531059349127182) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101305041) (lf 8560262110191096102934) (lf 15101305041) (lf 15101305041)) (lf 3285391)) (node (node (lf 59926672416781) (lf 139651399532616) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107668971721) (lf 1130533260654116912) (lf 128107668971721) (lf 128107668971721)) (node (lf 136355080093896) (lf 1044931877552914470) (lf 136355080093896) (lf 136355080093896)) (lf 3162439))) (node (node (node (lf 1543626759) (lf 783715955963707422) (lf 1543626759) (lf 1543626759)) (node (lf 9002857885867424759956) (lf 8265006135112823734324) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510330671253) (lf 7674638242969750470664) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104933028021) (lf 9002983993249698086980) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1712305) (lf 918844286085726280) (lf 1712305) (lf 1712305)) (node (lf 12953559213) (lf 1130480481410842632) (lf 12953559213) (lf 12953559213)) (node (lf 2056415) (lf 9076536752677232869390) (lf 2056415) (lf 2056415)) (lf 2072827)) (node (node (lf 123158188507292) (lf 112161729380396) (lf 123158188507292) (lf 123158188507292)) (node (lf 1630279) (lf 828747553654112278) (lf 1630279) (lf 1630279)) (node (lf 1892547) (lf 7305703376888051138596) (lf 1892547) (lf 1892547)) (lf 3244303)) (node (node (lf 8707709976289488486564) (lf 136354475212896) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928551661581) (lf 972885282054144068) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307900154029) (lf 1098992666072973350) (lf 130307900154029) (lf 130307900154029)) (lf 3408225))) (node (node (node (lf 109960357789828) (lf 918828892922937388) (lf 109960357789828) (lf 109960357789828)) (node (lf 1107989974220161174) (lf 9298122883533751631926) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 122610110881991) (lf 9076680864566774104072) (lf 122610110881991) (lf 122610110881991)) (node (lf 113039213253971786519593014) (lf 9076861052532334362712) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 810733704834072708) (lf 1144030864524427348) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8523341879) (lf 891797947497889800) (lf 8523341879) (lf 8523341879)) (node (lf 8389369885) (lf 828743699055034388) (lf 8389369885) (lf 8389369885)) (lf 115457101795695841518534718)) (node (node (lf 3691372583) (lf 139649654702126) (lf 3691372583) (lf 3691372583)) (node (lf 40136939708425) (lf 1071946881670430756) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241477) (lf 7674728330355460833316) (lf 15638241477) (lf 15638241477)) (lf 3490079)) (node (node (lf 131403384971407) (lf 8265006121918684200988) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027382927) (lf 1130538759688732742) (lf 14027382927) (lf 14027382927)) (node (lf 17114718439) (lf 9076626843361478115376) (lf 17114718439) (lf 17114718439)) (lf 3252619))))) (node (node (node (node (node (lf 548883) (lf 3187075) (lf 548883) (lf 548883)) (node (lf 1071961176731410574) (lf 9298077833243826683932) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 999913480043151502) (lf 1071971070926241872) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 7449976937) (lf 8707746005082144538672) (lf 7449976937) (lf 7449976937))) (node (node (lf 42334217805837) (lf 1135001675037114412) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362543159) (lf 9372080996614564446262) (lf 4362543159) (lf 4362543159)) (node (lf 118211661586583) (lf 9002902895471056437256) (lf 118211661586583) (lf 118211661586583)) (lf 140204444672243)) (node (node (lf 954862087519248516) (lf 1135024766928781398) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12953575599) (lf 1130522262853320712) (lf 12953575599) (lf 12953575599)) (node (lf 14832804045) (lf 8560117993903508357140) (lf 14832804045) (lf 14832804045)) (lf 9408965512754617893054)) (node (node (lf 7046750245) (lf 116560312827956) (lf 7046750245) (lf 7046750245)) (node (lf 48933166964745) (lf 107762541953062) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443547845) (lf 9002893903664964468772) (lf 16443547845) (lf 16443547845)) (lf 3326247))) (node (node (node (lf 1089541) (lf 13087719478) (lf 1089541) (lf 1089541)) (node (lf 105564995961004) (lf 7822284272944942678060) (lf 105564995961004) (lf 105564995961004)) (node (lf 1843409) (lf 1130534364192292972) (lf 1843409) (lf 1843409)) (node (lf 860209) (lf 7674728341350577111096) (lf 860209) (lf 860209))) (node (node (lf 1215997190170861574) (lf 954862087988478004) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 516139) (lf 9371954901322555981888) (lf 516139) (lf 516139)) (node (lf 66526963769429) (lf 738667307253137420) (lf 66526963769429) (lf 66526963769429)) (lf 9372058511608756486326)) (node (node (lf 963870386419851398) (lf 95667980976156) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12953559225) (lf 1130500272888872972) (lf 12953559225) (lf 12953559225)) (node (lf 17114587351) (lf 792716001010827286) (lf 17114587351) (lf 17114587351)) (lf 8389402689)) (node (node (lf 7046897673) (lf 116561118134336) (lf 7046897673) (lf 7046897673)) (node (lf 119311039013063) (lf 1130504673351368752) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040911047) (lf 9002983975657512042532) (lf 16040911047) (lf 16040911047)) (lf 3350935))) (node (node (node (lf 11074117765) (lf 17047249022) (lf 11074117765) (lf 11074117765)) (node (lf 93091568025198314593337364) (lf 8264961095818015064110) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135043605) (lf 9002749773083725561864) (lf 64327135043605) (lf 64327135043605)) (node (lf 112434676557187077582389332) (lf 9003083065844430651448) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1712271) (lf 1144014371850010678) (lf 1712271) (lf 1712271)) (node (lf 2056347) (lf 9371909876321398472788) (lf 2056347) (lf 2056347)) (node (lf 1117012018962530504) (lf 8707800028486463782924) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 136905641238745)) (node (node (lf 10551960982613777399830) (lf 112160789856286) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 117111747322053) (lf 738671711003901972) (lf 117111747322053) (lf 117111747322053)) (node (lf 827427) (lf 882795691481808932) (lf 827427) (lf 827427)) (lf 3449251)) (node (node (lf 90673421238059478307651596) (lf 138552156323916) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7969930299079227113608) (lf 1130512370469748792) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726091) (lf 936849882931986470) (lf 15906726091) (lf 15906726091)) (lf 3342663))) (node (node (node (lf 4765048839) (lf 1008913529518686238) (lf 4765048839) (lf 4765048839)) (node (lf 31339772698647) (lf 8265096207105371308084) (lf 31339772698647) (lf 31339772698647)) (node (lf 9002984002601856041108) (lf 7674674271766769500168) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664330421) (lf 8707800060372300988486) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14161191059) (lf 1008918477656555596) (lf 14161191059) (lf 14161191059)) (node (lf 16980091061) (lf 698140414741495816) (lf 16980091061) (lf 16980091061)) (node (lf 2056395) (lf 6789077440436839301140) (lf 2056395) (lf 2056395)) (lf 8389566573)) (node (node (lf 1351717) (lf 138550008840236) (lf 1351717) (lf 1351717)) (node (lf 14430052551) (lf 1130500274499485732) (lf 14430052551) (lf 14430052551)) (node (lf 1990819) (lf 8781442902787499622436) (lf 1990819) (lf 1990819)) (lf 3277079)) (node (node (lf 1433647) (lf 139654889193596) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 1130533261996294212) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135037413930598604) (lf 1099008059235991590) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3309923)))) (node (node (node (node (lf 1204357) (lf 3473789) (lf 1204357) (lf 1204357)) (node (lf 35737416622125) (lf 9150359766565317345310) (lf 35737416622125) (lf 35737416622125)) (node (lf 1071978770662473870) (lf 1044953871208480856) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7449944145) (lf 8707755012281399296048) (lf 7449944145) (lf 7449944145))) (node (node (lf 11610988677) (lf 819750800632234030) (lf 11610988677) (lf 11610988677)) (node (lf 66524816023605) (lf 9298059838636526469184) (lf 66524816023605) (lf 66524816023605)) (node (lf 8191327264458147414166) (lf 9002947931467330224136) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 140204444672215)) (node (node (lf 47832446984211) (lf 1135030262339436640) (lf 47832446984211) (lf 47832446984211)) (node (lf 12819292319) (lf 1130533257969762312) (lf 12819292319) (lf 12819292319)) (node (lf 14832738461) (lf 7674737328758622568468) (lf 14832738461) (lf 14832738461)) (lf 8523849793)) (node (node (lf 3825524745) (lf 138550545711156) (lf 3825524745) (lf 3825524745)) (node (lf 44535120437257) (lf 114359611818022) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449944167) (lf 8560181053094384680996) (lf 7449944167) (lf 7449944167)) (lf 3457325))) (node (node (node (lf 4630585349) (lf 13423108168) (lf 4630585349) (lf 4630585349)) (node (lf 12148170899) (lf 8265042159511796252716) (lf 12148170899) (lf 12148170899)) (node (lf 5839167571) (lf 1108016360619688046) (lf 5839167571) (lf 5839167571)) (node (lf 7986913395) (lf 7674737348549831868472) (lf 7986913395) (lf 7986913395))) (node (node (lf 1302671) (lf 1135006073083625524) (lf 1302671) (lf 1302671)) (node (lf 1548459) (lf 7822338331533634011208) (lf 1548459) (lf 1548459)) (node (lf 12691900407449987481672) (lf 7305649320498383061004) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 66528440393785)) (node (node (lf 1286299) (lf 112160655638556) (lf 1286299) (lf 1286299)) (node (lf 565315) (lf 1044920335097200652) (lf 565315) (lf 565315)) (node (lf 17114587295) (lf 1062931982679588886) (lf 17114587295) (lf 17114587295)) (lf 794689)) (node (node (lf 11611234443) (lf 138551351017536) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147913) (lf 1130512369932877872) (lf 128106595147913) (lf 128106595147913)) (node (lf 860233) (lf 9003074047650059616292) (lf 860233) (lf 860233)) (lf 3547567))) (node (node (node (lf 13221798021) (lf 864780749122306076) (lf 13221798021) (lf 13221798021)) (node (lf 103916265447573) (lf 9298167915131978907694) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311307530389) (lf 972852292208607240) (lf 119311307530389) (lf 119311307530389)) (node (lf 112434676557187076642734132) (lf 7969930296323065118788) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 14026907785) (lf 954868685058244672) (lf 14026907785) (lf 14026907785)) (node (lf 4362575917) (lf 9372062999808240975958) (lf 4362575917) (lf 4362575917)) (node (lf 1827037) (lf 6493992582353198022670) (lf 1827037) (lf 1827037)) (lf 1121531563521933528)) (node (node (lf 15100797085) (lf 138549069316126) (lf 15100797085) (lf 15100797085)) (node (lf 125908377247941) (lf 1130517865612050452) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892581) (lf 1044925280483065892) (lf 1892581) (lf 1892581)) (lf 3227913)) (node (node (lf 103915728511141) (lf 136353669906516) (lf 103915728511141) (lf 103915728511141)) (node (lf 1679563) (lf 1062950677531951160) (lf 1679563) (lf 1679563)) (node (lf 1941613) (lf 936856480001851430) (lf 1941613) (lf 1941613)) (lf 3424599))) (node (node (node (lf 10134610055) (lf 1144003926154002462) (lf 10134610055) (lf 10134610055)) (node (lf 93694038668630720082395158) (lf 9150593965840568942644) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426915254343) (lf 9002839845076273135624) (lf 65426915254343) (lf 65426915254343)) (node (lf 9298262528114529304756) (lf 8707836094666878156880) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 29139004465171) (lf 1144026466477916236) (lf 29139004465171) (lf 29139004465171)) (node (lf 1564735) (lf 137997836402696) (lf 1564735) (lf 1564735)) (node (lf 6510321749) (lf 7231862348601457147924) (lf 6510321749) (lf 6510321749)) (lf 1139548161054703836)) (node (node (lf 125906229502117) (lf 105564793733166) (lf 125906229502117) (lf 125906229502117)) (node (lf 14430036103) (lf 1130512369127571492) (lf 14430036103) (lf 14430036103)) (node (lf 7852630117) (lf 7305739405685070168100) (lf 7852630117) (lf 7852630117)) (lf 3440925)) (node (node (lf 61026184060943) (lf 8264925057125391384604) (lf 61026184060943) (lf 61026184060943)) (node (lf 8117504253868195217548) (lf 972886381565771846) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298226494919463764140) (lf 7305739412282139934768) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3178869)))) (node (node (node (node (lf 1204359) (lf 10940022812) (lf 1204359) (lf 1204359)) (node (lf 4362477613) (lf 9150593953745941037086) (lf 4362477613) (lf 4362477613)) (node (lf 6510223437) (lf 1071975468972752984) (lf 6510223437) (lf 6510223437)) (node (lf 7449747505) (lf 8781587024572645507120) (lf 7449747505) (lf 7449747505))) (node (node (lf 13758734477) (lf 954858784151855150) (lf 13758734477) (lf 13758734477)) (node (lf 136902151184567) (lf 9150503900445091135552) (lf 136902151184567) (lf 136902151184567)) (node (lf 9076798001593970114710) (lf 9002983960264349253640) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 136905775308983)) (node (node (lf 118208171532435) (lf 1135043456478969976) (lf 118208171532435) (lf 118208171532435)) (node (lf 17114325151) (lf 1130537656016338952) (lf 17114325151) (lf 17114325151)) (node (lf 8523604055) (lf 738672804811276310) (lf 8523604055) (lf 8523604055)) (lf 1040481)) (node (node (lf 3288637449) (lf 116560447045686) (lf 3288637449) (lf 3288637449)) (node (lf 57730333810761) (lf 138004279394342) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449927719) (lf 7969930278730879074340) (lf 7449927719) (lf 7449927719)) (lf 3424565))) (node (node (node (lf 2483200005) (lf 14362894422) (lf 2483200005) (lf 2483200005)) (node (lf 1482805) (lf 8265096202707324796972) (lf 1482805) (lf 1482805)) (node (lf 16309215443) (lf 6789077433839769534472) (lf 16309215443) (lf 16309215443)) (node (lf 16577880243) (lf 8560226100085774745656) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745222791) (lf 954863187500105782) (lf 11745222791) (lf 11745222791)) (node (lf 1564843) (lf 9298167929425630068808) (lf 1564843) (lf 1564843)) (node (lf 136904298930391) (lf 8707601870102859120652) (lf 136904298930391) (lf 136904298930391)) (lf 66528306077785)) (node (node (lf 1286173) (lf 136349911810076) (lf 1286173) (lf 1286173)) (node (lf 1663171) (lf 1071941932861472780) (lf 1663171) (lf 1663171)) (node (lf 15101321433) (lf 8707655918795945803798) (lf 15101321433) (lf 15101321433)) (lf 3219847)) (node (node (lf 26941055131685) (lf 123158724870216) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107668906181) (lf 1044931880975925296) (lf 128107668906181) (lf 128107668906181)) (node (lf 136355080093924) (lf 882802288551657510) (lf 136355080093924) (lf 136355080093924)) (lf 3260741))) (node (node (node (lf 1543577607) (lf 1116999920441557020) (lf 1543577607) (lf 1543577607)) (node (lf 134702322458773) (lf 7379562419573154644020) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704738771141) (lf 6789194527430081380360) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104664576181) (lf 9076734940747651481668) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1450121) (lf 1135012670153392192) (lf 1450121) (lf 1450121)) (node (lf 8389107765) (lf 9372081019704308629600) (lf 8389107765) (lf 8389107765)) (node (lf 1810587) (lf 7674584203072756809742) (lf 1810587) (lf 1810587)) (lf 1121530463204868280)) (node (node (lf 1843357) (lf 100067101294636) (lf 1843357) (lf 1843357)) (node (lf 8412634141899923931268) (lf 1071941933398343700) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876131) (lf 1107975676205776932) (lf 1876131) (lf 1876131)) (lf 3244301)) (node (node (lf 130304007577741) (lf 136353804124246) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928820162629) (lf 1130512371275055172) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315497005) (lf 972891874627551270) (lf 7315497005) (lf 7315497005)) (lf 3293529))) (node (node (node (lf 1122313) (lf 810742501865848876) (lf 1122313) (lf 1122313)) (node (lf 135802102669463) (lf 9298077847537477845046) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038939215151126) (lf 8560172030501967134728) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528440148023) (lf 9076843033735778336848) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 99516339626131) (lf 1117009266760155220) (lf 99516339626131) (lf 99516339626131)) (node (lf 8523358271) (lf 1130504670667014152) (lf 8523358271) (lf 8523358271)) (node (lf 6241820749) (lf 8707601874500905631764) (lf 6241820749) (lf 6241820749)) (lf 9335178535360133824700)) (node (node (lf 1026919682631049378) (lf 123156980039726) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 44535120453701) (lf 1044925283906158628) (lf 44535120453701) (lf 44535120453701)) (node (lf 6778560549) (lf 8707691955289546227748) (lf 6778560549) (lf 6778560549)) (lf 3359007)) (node (node (lf 131403519221931) (lf 7379562406379015110684) (lf 131403519221931) (lf 131403519221931)) (node (lf 8707854109071898083468) (lf 1130533262130511942) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718443) (lf 8707691961886615994416) (lf 17114718443) (lf 17114718443)) (lf 3342709)))) (node (node (node (node (lf 1335435) (lf 11678277678) (lf 1335435) (lf 1335435)) (node (lf 106114751783085) (lf 8264952087519248678956) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101206733) (lf 1099005862830047336) (lf 15101206733) (lf 15101206733)) (node (lf 893009) (lf 8707908134668730171440) (lf 893009) (lf 893009))) (node (node (lf 25840603750411) (lf 1116999921649516590) (lf 25840603750411) (lf 25840603750411)) (node (lf 136351858475188) (lf 9298122889031309770816) (lf 136351858475188) (lf 136351858475188)) (node (lf 66526426882133) (lf 6051171644292049518604) (lf 66526426882133) (lf 66526426882133)) (lf 140204310323383)) (node (node (lf 819742003734659206) (lf 1144052854756982908) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11806208975238779568176) (lf 738675560435449868) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1843423) (lf 7305649325995941199894) (lf 1843423) (lf 1843423)) (lf 8389599329)) (node (node (lf 7046733833) (lf 138550679928886) (lf 7046733833) (lf 7046733833)) (node (lf 114912455614661) (lf 138004682096678) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040927463) (lf 9002947946860493013028) (lf 16040927463) (lf 16040927463)) (lf 3359035))) (node (node (node (lf 10000343173) (lf 16644595832) (lf 10000343173) (lf 10000343173)) (node (lf 64325255864357) (lf 9371954890327439704108) (lf 64325255864357) (lf 64325255864357)) (node (lf 1744981) (lf 7674584199774221926408) (lf 1744981) (lf 1744981)) (node (lf 68727597867093) (lf 9002983986652628320312) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11879440525) (lf 1008906383028650038) (lf 11879440525) (lf 11879440525)) (node (lf 1466523) (lf 9150593979034708475980) (lf 1466523) (lf 1466523)) (node (lf 136903762026697) (lf 7231952416195958210572) (lf 136903762026697) (lf 136903762026697)) (lf 136905775554745)) (node (node (lf 103914386137229) (lf 95668115193886) (lf 103914386137229) (lf 103914386137229)) (node (lf 97926090784102505085681668) (lf 1062934733740933134) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101272273) (lf 8707836062781040951318) (lf 15101272273) (lf 15101272273)) (lf 3293443)) (node (node (lf 59926403915789) (lf 116561923440716) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311039013001) (lf 1071953478740197424) (lf 119311039013001) (lf 119311039013001)) (node (lf 136355080077512) (lf 1062946276330831910) (lf 136355080077512) (lf 136355080077512)) (lf 3211591))) (node (node (node (lf 2617368583) (lf 810737553727979550) (lf 2617368583) (lf 2617368583)) (node (lf 9002839869819446395028) (lf 8265042163909842763828) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470204565) (lf 7969786148149640167432) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905641205941) (lf 9076843027138708570180) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 936845489046913160) (lf 1135017070347386952) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 12953559197) (lf 698136016694919176) (lf 12953559197) (lf 12953559197)) (node (lf 1826971) (lf 936826793187655694) (lf 1826971) (lf 1826971)) (lf 2089211)) (node (node (lf 319523) (lf 116559775957036) (lf 319523) (lf 319523)) (node (lf 12027664485213765386246) (lf 1130531059885998102) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1892515) (lf 7674638258362913259556) (lf 1892515) (lf 1892515)) (lf 3195157)) (node (node (lf 8707655931444491223180) (lf 138553498501216) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827885064449117683724) (lf 1130522266879852612) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127590605) (lf 1044953867785797670) (lf 139104127590605) (lf 139104127590605)) (lf 3514795))) (node (node (node (lf 1006739467) (lf 918841537910636588) (lf 1006739467) (lf 1006739467)) (node (lf 1515577) (lf 9371909859828724056118) (lf 1515577) (lf 1515577)) (node (lf 135804250415303) (lf 7674737322161552801800) (lf 135804250415303) (lf 135804250415303)) (node (lf 113039213253971786519461942) (lf 8781713156148537688168) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 954848892909928580) (lf 1144030866671910996) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4228243487) (lf 1130512367248523272) (lf 4228243487) (lf 4228243487)) (node (lf 15101305045) (lf 936830091722539028) (lf 15101305045) (lf 15101305045)) (lf 1148555360443678942)) (node (node (lf 88859811120685952352403462) (lf 100067638165556) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852103) (lf 1107975678689460260) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638241445) (lf 7969876235535350530084) (lf 15638241445) (lf 15638241445)) (lf 3211559)) (node (node (lf 855780697969082510) (lf 9371810766343270563868) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 16040730767) (lf 1130522267685158992) (lf 16040730767) (lf 16040730767)) (node (lf 140203773452463) (lf 7305793455477668479024) (lf 140203773452463) (lf 140203773452463)) (lf 3277175))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1071961176664260750) (lf 9150539909450900865052) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1071971074081079438) (lf 1130534362313244752) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 909421) (lf 8781532981377116962864) (lf 909421) (lf 909421))) (node (node (lf 9887797121270128132100) (lf 1144008874291871788) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 66524816023607) (lf 7527172407557188288576) (lf 66524816023607) (lf 66524816023607)) (node (lf 135804653068487) (lf 7969930263337716285448) (lf 135804653068487) (lf 135804653068487)) (lf 136905775538391)) (node (node (lf 1237015) (lf 1144031966183538774) (lf 1237015) (lf 1237015)) (node (lf 12953575583) (lf 1044920334828765192) (lf 12953575583) (lf 12953575583)) (node (lf 16980353237) (lf 9076626827968315326484) (lf 16980353237) (lf 16980353237)) (lf 8523849849)) (node (node (lf 3825606695) (lf 117659824472116) (lf 3825606695) (lf 3825606695)) (node (lf 57729259986953) (lf 138001863180326) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547813) (lf 9076680879959936892964) (lf 16443547813) (lf 16443547813)) (lf 3457321))) (node (node (node (lf 872488965) (lf 12886237248) (lf 872488965) (lf 872488965)) (node (lf 1466419) (lf 7896071249239915102252) (lf 1466419) (lf 1466419)) (node (lf 123709085556937) (lf 1099008061853302892) (lf 123709085556937) (lf 123709085556937)) (node (lf 7047094321) (lf 7969876246530466807864) (lf 7047094321) (lf 7047094321))) (node (node (lf 1171595) (lf 1008905283517022260) (lf 1171595) (lf 1171595)) (node (lf 94905178124558540946620442) (lf 9298276011418640646208) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 103972048137830297584173128) (lf 6493992581253686394892) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 2039929)) (node (node (lf 7896026205551422750854) (lf 98966515908636) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953559217) (lf 882790748511567884) (lf 12953559217) (lf 12953559217)) (node (lf 14967038111) (lf 828744798566662166) (lf 14967038111) (lf 14967038111)) (lf 991329)) (node (node (lf 10920940896786848186376) (lf 117660629778496) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 128107132035271) (lf 882802294390292528) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577781959) (lf 9076770951952484466724) (lf 16577781959) (lf 16577781959)) (lf 3375425))) (node (node (node (lf 13221601413) (lf 734173611149213724) (lf 13221601413) (lf 13221601413)) (node (lf 101716973740197) (lf 7527172397661583638574) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400632852) (lf 792708304429432840) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 112434676557187077582389300) (lf 7674737355146901635140) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14027202703) (lf 1144021519950659638) (lf 14027202703) (lf 14027202703)) (node (lf 9224227824150015983770) (lf 9150593983432754987092) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1117015867454570696) (lf 9076861010750892507148) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 136905641238713)) (node (node (lf 10551960982613777399822) (lf 116558836432926) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125907840344261) (lf 85222083575828) (lf 125907840344261) (lf 125907840344261)) (node (lf 942183) (lf 891802890870767652) (lf 942183) (lf 942183)) (lf 3514795)) (node (node (lf 90673421238059478307602444) (lf 139651667968076) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8560226109437932765320) (lf 1130517868027969592) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943819) (lf 972878680487821350) (lf 16040943819) (lf 16040943819)) (lf 3457357))) (node (node (node (lf 9597689991) (lf 1116982328389730334) (lf 9597689991) (lf 9597689991)) (node (lf 65424767508519) (lf 9150539922645040398388) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002017000365523092) (lf 7969822176946659196936) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9298276040563618513108) (lf 8560262136579375169606) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14161207443) (lf 1008918479804039244) (lf 14161207443) (lf 14161207443)) (node (lf 12684992669) (lf 1130485978969063432) (lf 12684992669) (lf 12684992669)) (node (lf 1663131) (lf 738671705299648532) (lf 1663131) (lf 1663131)) (lf 114852565098911132447113276)) (node (node (lf 3557138469) (lf 139649520484396) (lf 3557138469) (lf 3557138469)) (node (lf 15503794375) (lf 828752501791981604) (lf 15503794375) (lf 15503794375)) (node (lf 8929278100447367282850) (lf 9002803831672416895012) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326231)) (node (node (lf 26941189349415) (lf 8264852999531353325596) (lf 26941189349415) (lf 26941189349415)) (node (lf 130306960629957) (lf 1071964473856475204) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135037413930598572) (lf 1108015258624950310) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3342691)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 3288719405) (lf 8264925058224903012382) (lf 3288719405) (lf 3288719405)) (node (lf 1712209) (lf 1130531064315183192) (lf 1712209) (lf 1712209)) (node (lf 7449944113) (lf 7969930285327948841008) (lf 7449944113) (lf 7449944113))) (node (node (lf 13758472325) (lf 864786796906020910) (lf 13758472325) (lf 13758472325)) (node (lf 8120639541) (lf 7822338327135587500096) (lf 8120639541) (lf 8120639541)) (node (lf 9076798002144061571222) (lf 9076734907762302648328) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 140204444672183)) (node (node (lf 47832447049751) (lf 1135030264486920288) (lf 47832447049751) (lf 47832447049751)) (node (lf 17114325175) (lf 1071941932593037320) (lf 17114325175) (lf 17114325175)) (node (lf 16980353181) (lf 8560226080294565445652) (lf 16980353181) (lf 16980353181)) (lf 1040505)) (node (node (lf 7046897703) (lf 139650057355316) (lf 7046897703) (lf 7046897703)) (node (lf 57730333745221) (lf 138002668584998) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274567) (lf 8707755005684329529380) (lf 7047274567) (lf 7047274567)) (lf 3506477))) (node (node (node (lf 1409392645) (lf 14228414548) (lf 1409392645) (lf 1409392645)) (node (lf 16308936883) (lf 7822338316140471222316) (lf 16308936883) (lf 16308936883)) (node (lf 14430150867) (lf 7231790284410349322248) (lf 14430150867) (lf 14430150867)) (node (lf 16577896691) (lf 8707755016679445807160) (lf 16577896691) (lf 16577896691))) (node (node (lf 1433743) (lf 1144013272338382900) (lf 1433743) (lf 1433743)) (node (lf 1548443) (lf 8265060189303468556360) (lf 1548443) (lf 1548443)) (node (lf 123709622509781) (lf 7674584201973245181964) (lf 123709622509781) (lf 123709622509781)) (lf 8121147481)) (node (node (lf 1302683) (lf 116558702215196) (lf 1302683) (lf 1302683)) (node (lf 581699) (lf 1130531059214909452) (lf 581699) (lf 581699)) (node (lf 1843297) (lf 1107967979624382486) (lf 1843297) (lf 1843297)) (lf 3162371)) (node (node (lf 15772000427) (lf 139650862661696) (lf 15772000427) (lf 15772000427)) (node (lf 119311039013061) (lf 936845489918836784) (lf 119311039013061) (lf 119311039013061)) (node (lf 136904835915977) (lf 9076861023945032040484) (lf 136904835915977) (lf 136904835915977)) (lf 3178821))) (node (node (node (lf 7231862348606289805445) (lf 954852741669879836) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101716973625493) (lf 9371954891426951331886) (lf 101716973625493) (lf 101716973625493)) (node (lf 117112149942421) (lf 1044909887320277000) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104933028083) (lf 8560226106682844512324) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1450125) (lf 963877535526600768) (lf 1450125) (lf 1450125)) (node (lf 4362575901) (lf 9372081014206750490710) (lf 4362575901) (lf 4362575901)) (node (lf 1810643) (lf 6789140487533087719438) (lf 1810643) (lf 1810643)) (lf 1121531563521933496)) (node (node (lf 1581215) (lf 139648580960286) (lf 1581215) (lf 1581215)) (node (lf 117111747289221) (lf 1044920335634071572) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925349) (lf 1062939679260983332) (lf 1925349) (lf 1925349)) (lf 3260681)) (node (node (lf 97318390243469) (lf 138552693194836) (lf 97318390243469) (lf 97318390243469)) (node (lf 1925323) (lf 1130533261190987832) (lf 1925323) (lf 1925323)) (node (lf 68726792478797) (lf 1062957271447273510) (lf 68726792478797) (lf 68726792478797)) (lf 3178841))) (node (node (node (lf 13355835527) (lf 1144021518340046878) (lf 13355835527) (lf 13355835527)) (node (lf 93696104730989123407855638) (lf 9298167918430513791028) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106488855) (lf 7305793433487435923464) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 9002983999846767853648) (lf 2023543) (lf 2023543))) (node (node (lf 29139004465157) (lf 963886881576763476) (lf 29139004465157) (lf 29139004465157)) (node (lf 4362592311) (lf 792718755695558664) (lf 4362592311) (lf 4362592311)) (node (lf 6510321741) (lf 7305649324896429572116) (lf 6510321741) (lf 6510321741)) (lf 1139548161054703804)) (node (node (lf 125905692565637) (lf 112161863598126) (lf 125905692565637) (lf 125905692565637)) (node (lf 15503777927) (lf 936838892849070116) (lf 15503777927) (lf 15503777927)) (node (lf 7315693637) (lf 7674674287159932289060) (lf 7315693637) (lf 7315693637)) (lf 3473693)) (node (node (lf 25841409253391) (lf 8264952078723155656732) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707800064226900869260) (lf 1130522267014070342) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1135037413527748780) (lf 7674674293757002055728) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3195253)))) (node (node (node (node (lf 1335431) (lf 10940039198) (lf 1335431) (lf 1335431)) (node (lf 401453) (lf 9298167906335885885470) (lf 401453) (lf 401453)) (node (lf 6510223433) (lf 1062977065811017832) (lf 6510223433) (lf 6510223433)) (node (lf 893033) (lf 9002947953457562779696) (lf 893033) (lf 893033))) (node (node (lf 112710479093893) (lf 1008901984982138926) (lf 112710479093893) (lf 112710479093893)) (node (lf 136902151184565) (lf 9371864829330008408128) (lf 136902151184565) (lf 136902151184565)) (node (lf 1777753) (lf 8707908112678497615880) (lf 1777753) (lf 1777753)) (lf 140204310421719)) (node (node (lf 100615985488007) (lf 1135043458626453624) (lf 100615985488007) (lf 100615985488007)) (node (lf 9371810785588483047582) (lf 1107970729612066824) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6376054815) (lf 6493992586751244533782) (lf 6376054815) (lf 6376054815)) (lf 1040449)) (node (node (lf 7046832165) (lf 117659958689846) (lf 7046832165) (lf 7046832165)) (node (lf 48933703852041) (lf 129752774836262) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986798663) (lf 8560226089090658467876) (lf 7986798663) (lf 7986798663)) (lf 3359031))) (node (node (node (lf 4630683653) (lf 15033720928) (lf 4630683653) (lf 4630683653)) (node (lf 64325255864371) (lf 8265105209906579554348) (lf 64325255864371) (lf 64325255864371)) (node (lf 14430134419) (lf 738665108229881864) (lf 14430134419) (lf 14430134419)) (node (lf 16309182643) (lf 8707800052675719594040) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745353871) (lf 963870386754863158) (lf 11745353871) (lf 11745353871)) (node (lf 1564827) (lf 8265096220299510841420) (lf 1564827) (lf 1564827)) (node (lf 136903762043081) (lf 828739301008523276) (lf 136903762043081) (lf 136903762043081)) (lf 66528305946681)) (node (node (lf 10478164998020038606868) (lf 138548935098396) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1728707) (lf 85221680922638) (lf 1728707) (lf 1728707)) (node (lf 15101321425) (lf 9076590800270807924758) (lf 15101321425) (lf 15101321425)) (lf 3227907)) (node (node (lf 26941055082509) (lf 136352864600136) (lf 26941055082509) (lf 26941055082509)) (node (lf 119310502109321) (lf 1130531061630828592) (lf 119310502109321) (lf 119310502109321)) (node (lf 128108541542600) (lf 936845484885409830) (lf 128108541542600) (lf 128108541542600)) (lf 3293509))) (node (node (node (lf 2617319431) (lf 1144003926019784732) (lf 2617319431) (lf 2617319431)) (node (lf 6936804533563976614036) (lf 7527136372163099492404) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311307415701) (lf 7231916385199915925512) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104933028069) (lf 8560262135479863541828) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1712265) (lf 1144019869408149568) (lf 1712265) (lf 1712265)) (node (lf 4094009373) (lf 9372081032898448162936) (lf 4094009373) (lf 4094009373)) (node (lf 1827027) (lf 7969732108252646506510) (lf 1827027) (lf 1827027)) (lf 1024123)) (node (node (lf 15101075613) (lf 105564659515436) (lf 15101075613) (lf 15101075613)) (node (lf 8412670170696942895236) (lf 85222217793558) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925351) (lf 6789194542823244169252) (lf 1925351) (lf 1925351)) (lf 3162383)) (node (node (lf 130303739076749) (lf 138552827412566) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 936856485035114564) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127639757) (lf 1044949469739221030) (lf 139104127639757) (lf 139104127639757)) (lf 3318163))) (node (node (node (lf 1188989884648439812) (lf 819749701120606252) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 855785096552530070) (lf 9298113876334496874550) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 119311441748167) (lf 8707745983091911983112) (lf 119311441748167) (lf 119311441748167)) (node (lf 69826975031351) (lf 8781713142954398154832) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 99516339626117) (lf 1135023665269669972) (lf 99516339626117) (lf 99516339626117)) (node (lf 4228309039) (lf 882790748243132424) (lf 4228309039) (lf 4228309039)) (node (lf 6241820701) (lf 8781388850795878055956) (lf 6241820701) (lf 6241820701)) (lf 2089087)) (node (node (lf 1026915284114751620) (lf 136351119769646) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964805) (lf 1130531060825522212) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906709733) (lf 9002839860469435924516) (lf 15906709733) (lf 15906709733)) (lf 3408159)) (node (node (lf 131404458762415) (lf 7822284264148849655836) (lf 131404458762415) (lf 131404458762415)) (node (lf 14027415751) (lf 1130534361642156102) (lf 14027415751) (lf 14027415751)) (node (lf 140203773485231) (lf 8781478938181588418608) (lf 140203773485231) (lf 140203773485231)) (lf 3162487)))) (node (node (node (node (lf 1335443) (lf 12080021539) (lf 1335443) (lf 1335443)) (node (lf 11879702701) (lf 9297978762848117375020) (lf 11879702701) (lf 11879702701)) (node (lf 1712333) (lf 1130537662458789992) (lf 1712333) (lf 1712333)) (node (lf 892977) (lf 8781695110963702595632) (lf 892977) (lf 892977))) (node (node (lf 9961448981879698046982) (lf 1135002774548742190) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 136352328261814) (lf 9371909865326282195008) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332287348809) (lf 6051198665889813790732) (lf 53332287348809) (lf 53332287348809)) (lf 140204310192311)) (node (node (lf 963857191810515078) (lf 1144052856904466556) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953575609) (lf 85221546704908) (lf 12953575609) (lf 12953575609)) (node (lf 17114603743) (lf 7674584207470803320854) (lf 17114603743) (lf 17114603743)) (lf 8389599297)) (node (node (lf 3825606665) (lf 139650191573046) (lf 3825606665) (lf 3825606665)) (node (lf 119310502125765) (lf 134150821412902) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577798375) (lf 9076734923155465437220) (lf 16577798375) (lf 16577798375)) (lf 3391803))) (node (node (node (lf 11074084997) (lf 16912769148) (lf 11074084997) (lf 11074084997)) (node (lf 64325255864341) (lf 9372080991117006307372) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327403610181) (lf 7969732104954111623176) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727597867061) (lf 8707908139066776682552) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1171593) (lf 1008913531129298998) (lf 1171593) (lf 1171593)) (node (lf 2056371) (lf 9298167931624653324364) (lf 2056371) (lf 2056371)) (node (lf 136904298930377) (lf 7969822179145682452492) (lf 136904298930377) (lf 136904298930377)) (lf 136905775456473)) (node (node (lf 8117414155484147122316) (lf 98966650126366) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 97926681079912863791333380) (lf 1130533258372415502) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976714764496) (lf 8781623039076013375510) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3318163)) (node (node (lf 90671650296583557193433100) (lf 117661435084876) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128107132035209) (lf 1130534360165761072) (lf 128107132035209) (lf 128107132035209)) (node (lf 1925227) (lf 1098975073886666790) (lf 1925227) (lf 1925227)) (lf 3227975))) (node (node (node (lf 4764852231) (lf 819744752982736926) (lf 4764852231) (lf 4764852231)) (node (lf 9002857884217955877012) (lf 9298059832039456702516) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834406084) (lf 8560081958509419560968) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905641074869) (lf 9076861041537218084932) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1204243) (lf 954875276826345507) (lf 1204243) (lf 1204243)) (node (lf 16980123837) (lf 1130481580922486792) (lf 16980123837) (lf 16980123837)) (node (lf 1728715) (lf 7674638246268285353998) (lf 1728715) (lf 1728715)) (lf 2056435)) (node (node (lf 1351843) (lf 117659287601196) (lf 1351843) (lf 1351843)) (node (lf 12027736542807803314182) (lf 90170355662884) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1990891) (lf 7969786163542802956324) (lf 1990891) (lf 1990891)) (lf 3277077)) (node (node (lf 8707709976289488486540) (lf 139653010145376) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939109294114897932) (lf 1044942876092203076) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127590573) (lf 1062968266563715110) (lf 139104127590573) (lf 139104127590573)) (lf 3162467))) (node (node (node (lf 11476787339) (lf 1008900885470511148) (lf 11476787339) (lf 11476787339)) (node (lf 35737953558581) (lf 9150593966940080570422) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441649815) (lf 7969885227341442498568) (lf 119311441649815) (lf 119311441649815)) (node (lf 113038991888536552793096246) (lf 9076861061328427384936) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 954862087519248530) (lf 1008923977362178134) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8523341871) (lf 936833943771676680) (lf 8523341871) (lf 8523341871)) (node (lf 15101305037) (lf 7674638249566820237332) (lf 15101305037) (lf 15101305037)) (lf 1148555360443678910)) (node (node (lf 3288653861) (lf 105565196386356) (lf 3288653861) (lf 3288653861)) (node (lf 57729796874311) (lf 96767425511462) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443613413) (lf 8560172045895129923620) (lf 16443613413) (lf 16443613413)) (lf 3227943)) (node (node (lf 1071961176731410602) (lf 7822338307344378200092) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 16040648847) (lf 1130531063778312272) (lf 16040648847) (lf 16040648847)) (node (lf 16040911023) (lf 7674728336952530599984) (lf 16040911023) (lf 16040911023)) (lf 3309943))))))
set_option maxRecDepth 524288 in
private def p21948 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3d1c3178f531ade35240c48d5d1b3e166402b815d0d8e367431686cb1b2a1a9c1978f4108da1ef43e187bb0f7e201c3eb88050ff61f843ff87490eb6152c33c867f0b7e1bdc37c817b1b36000630181f90002335202ac0551ec13d1e2a785771ebe3d1a7b5c7a510013d1e2a78f6b1b3e362402c85971e9e16746a48d9b031a06246b78d5d1e8e36547a087c30fae1e0c79b815d04c605f40f880c319a93ca640387e10a951a0e2cb832f1e5211cc3e186831ee31f5c3ff4f6b8aee18d62cf85b48a9f366431a85a10a9e1a9c3178d9f1a9206346b786cb0d8e36546ce862d0dca3dac7b7c02d087e3ccc322873f8e7e1eda7b6c8050fed3dae6bd83a11ed315ec2db4f67874215ec3b2c5a10b6d18be3608f568a9f18d42d08d990eca3d8c6bd802d0c5e352402b854f031235740c68f371add153e6cf859902ba0cb46ca82630b6a153c2bc8d9d0d5618b479987b70fae1f943c187ff0a9605f433d85c11ecb079437b86031b3518be7b18d7b005a36546a48057031a35bc340862e9ec716841d08f0c9ec300b479986818d0201da7afc5a10b691d9631a8647875216ea31acd991b121d9435380591eba36547a98d6f0d821b1c6cf8d9d1a92165c7a0846d0c5a1b943de87c3100e1f5c3f787ff0c8a191c33f843d087e110c11a826b1af633c468f804b0c69000603b800101453d763658f579ea635ba3b2cd891b323d4c6b78d490eca15642a6859d0b3e366c2e08d9f0b36057402c832f1e8e36547a087bd0f76201c40287e10e92152c03b862d005a00a46ce8d7b19e21174129866a9e8f01647a1cf471e851d966a481891aba166c7ab8d951e6e098c02c87651a3e09d46cf8f410f7620143a48077005a35ec2bd85b48ecb0164197846f0eca0d827adc50f02b53d663de8ef49eaf3d1c6a480591e873d0c03b47658f761f0440287e90e921d94001c077000604427aac01b01313d4e0c68d489ea3170c2f44f4f8aee16d27a2c3311e8918be196802d06823ccc220862f1b3a094c6784f4d8912347a776c76b0eed1a0677687b08cfb04f408145478d02151c33e4f4b805a3cca317c02d06823ccc21e8d9d0af218ba7a2c04b1e893d2621e8457068235ea7a3c025005a00a46788d7b08ae0cc42bd8f45876a0d5a7a1c7510f4a1f1477a4f41865e165c23683609e7f002400a845701f93cf638b89ba9e771e943e24f398012005422c825302013cde194829e9e6b13641f54f019e021eba2afc55f0c053cce1968571087e0d02798c7a50f8a0d7a771c23f01e50d76197835c89270ccc1d18ee28923124426b84929e5f10bc2474f2d8b0a11547724f2b8056009c6574f298b2e11cc1b04f2780d201ea792c5a700d60dc2791c5790d8a16e2790c5790d8e16e278fc05b00fa001a78ec03f1e3701ac03d4f198efe3c5e3fd875a9e2b11fc1b84f13801a002408e4f118012047a130c68d0d1e048212ec26105560972787c52306ca122a753c3131d4d3c362bd85b2824b134c266830f0e010486092801502413c2e1e684048bdf038c07d45eb8bde153c2f5470385620aa4381478d8fd61e32227c44f09d13c262e186029283250c49f827f12813c1e071811e9e0b15342a786029e07160474b4f01900a1eec1af463581c60402119ce95058e18d4119462f8c5e19aa77fce131c2a18147084efd866213f427f83588f37200c3cd46718cea19c44cf4efb886218e277cc161035a008a77bcb130d562c0a77ac59b06bf0cbc1af4ef38fd21fc2778c04b01f911e6073847908753bbe28e84049ddb201c3a547c99db61f22775c7bb100a1d22774c39906fe2bf2773c1ab03f93b9619883b71dc701041ab4ee18ace1b7c31984e89dbf0ed42d94edd8b3a16d219fc32d067d3b6e40287ba9db3135427383ec8c631b7c3184ed7865a15ac1c5833e8c6318c42744ed58cca1bc2769c0e301f93b4629683150e053b3e282834507d91a7e36e85250d3e1c02265c3090dba1a1438043df8cc2194c2b343dd87ba132c1ef4ecd8dba0c24381447588ea1d143bc4ecb8e36276a764c71b14113b1e4ee870913bd3b167628aa50e122a8a762c7170e462b52761c9dd0e4626a2379c50b0de5172e1e786e10a5217d438182b50b95041636d86f10de618bc2bf856681ff03fc00681049d83057c01f858704a205e239ac0070e6a1cca75fc6dd0d0a1c0426b86389d7b0c4c3824ebb8af60d421d2c33307493ae623e83709d6f14141f847d38096040239dc73b0fa612a275ac0e302451c1636e87049d670cc40af804d00453ac628284e89687201c3ae473f8e7e1fca5a0cb43168213a23b0c589009a0d521d2c47f074a0dc23a1c7430ec1020609980809d5f1fa43e94a67847e299a754c4ff079a10741f647759d521dd2756c6dd0e053aae071811c9d53203c3ec4ea78dba14a430087029d4b1ecc3aac7fb0ea93a8e3da875f8fd21d7a750c4ff07d93a7e36d86f29d3b201c3d847cd8ed61f6a3c5c80b0f151d163a287cc9d371ec440387d09d331e54401876c9d0f152c74387ae8dff1b7437f4e978b86179a2dec1ab03fd16ee2dd854d0b793a560b08163058d3a4e3d4876b90161daa748c335066e13a2747c42d08e93a3609484fb026d1f7e114826e8e631cc43ef854a8f271fac3c94e8b8f4e3a2640787748ef71f743bd4e87900a1f7a3a3c7470ee13a162e582c109d1) (ReplayFast.packedGroup 6 0xddc61e8d7b0d5b010403d46838fd21f041b14679900a1d5a323c7850f4a1f141b14547807a01ea0fbc57b03ed11662948e90849b365c00083730b7507de22b8f4483eb203c3ce82a680ab08fc356898a80070dcc03d40019b2e000402881f500e201ac6a48d1f187a07dc02a86a70d961b043638d951b3e3674135859908e218b433f87fd10021fa43d2874f0ece000a02ac06b187a01c468f85a10c8e365402a85b483ef35240358c3d031a35ba0fac00100a2365c6c4854703ea01a468f8d49049a03540fb424d8b361a9c36586c10d8e36546cf8d9d08de3d04316826b1ebd07de6a4806719aa35740f4805100d2347c2cd815d065e07dc6ca846f06c21ef43e188070fae1ec43ae878302fa098c135829d1b3e08d42cf8f0d1af6092467882531b3a3ccc01980c9195d09260708441006e03ca0fbcd4900ce33546ae81e900a201a468f859b02ba002400a8b710782032465781f719e23ce46ce82491e9205f4131826b053a0a7c6cf824d02a6167c79f80fd0b7235ec2298ed50aee36640f183f503760f6c3728a32849315a42b884591dca35ea0fbc0e1005e1cca0facd970a8e36245b88b6f187a35242cd86830d4e1b2c36086c71b2a367c6ce87e508da18b43e187bb0fae20143ff87cf0cfe19e413186f70df2366c0c4859d1aba12a467883290532092412687b703ee07d416347b78c0608942e485c3019e0782254c44309511a0e6cb868300011cf62ab85b48d07352461e80510e7a06246ae86830f7620143a48c3d00ee033c79546839b2a36247a08d9f0b3e1a0a39ecf431b1118be28e853e8a8f3de42a0cd6f1ea630f2253c5771ea112162a0835e80ab15ec2bc8d7b00aa3672234c32d1e3d04266ca8d7b19e211046b78d9d04ba11945334001800230f46cb8109066616841d6837108d63cec35384850d961b043638d951b3e3674316807b1a92010401e84690b3235ec67887b70f6211042b887d7100e1fcc3ff87d10c8a129c33c44859e761a9c2d08333075a0dc42358d6f1f0618bc24484851b2a367c03d8041007a35ec6788441136212a439e84610cbe19643ea84fd130226e43eb89b505021ffc38585469f073cec2d08333075a0dc4291807b008200f46bd8cf10e7a1b1435c8d95091e110421789b09f03057406480bf195e335403e81e900ba05f478ccf1901453cee1d685ba8213000461e8d971b1204243538f790d961b043638d951b3e36742cb846d0c5a35240328f410f7a1f0c3dd88070fae20143d887ef0ffe1f3c33c846900f60ee46bd8571087e1914253c70b094d11a601280411e6635ea232c465099e11a278fc441006e12a43e887d5100e1f5c3d887ff0682150c33f47fb81aa35723adc2db03b11cf66788d6f1b3a097411f89808213365c0008c3d1b123de42dd83b91af60f046ca80c9195e00cc0848d490b3601940ae832f01aa02fc6ae8cd500fa07a439e829f029e047409080df08d6001c1b08f3b0e8104266cb8001187a36242dd83b91af603246578033078236541978d1f00c611bc6a4859b06c21f0c3df87d70ff61e0c3ad859b02ba018c06a80bf1aba3354399807d03d2027c084817c8e7b166c0ae826304ea05f46cf87851e763d02399c59b00ca0574197807d03d23c7c3a0873d0e661e943eb88070f8a1e0c3ac836102fa043c04f435786620d5a7a4c59b00ca0cbc3be8785100e1e943d887c506c211ac2628f4908ae00cc6bd4f7f81463df678b87be9ef7137c26c848a9ef335246b780d5030e35727bac2bb03f93d663d8880700ca3d627b9c5790b713dc615681fc9e1b0ee47864f61875216e22a2c331008e15127afc7c31ee219fa22cc45708b23d846bd4f4d84a611643354f37849a09241634f31879a102278ac5770b6d3aee35386bf0d8a367c6ce86f90c5a19ea75cc26704ca3d346cf46af8d5e2b32743c5c11d0d1a0e2da85bb0af60f12333c0e1022118be2d0833307523c522a7c55b0aba008a2a2c3e906a90c8e29184e884e70ccc2cf83a91d7109c62c9835e8003365c2a785410a8615a413886a704e6367c1918d991ea635bc36586c71b2a36746a4857100ae35ec00085a10b3a36246cd8f4108da1be47ba40018312357402b85b7074236247a0846d0f861eec3df87d7100a1fec3ff87490eb619fc33c817b0dee1be46cd85c300010c8e138856d1b3a1b1c7ab42738c5e09c62b48f5f1ee635240c48d5d031a35bc6c486671e9e15742ab859d1b3606246ae818d1ade199c6cf80570df23cdc2a285430a82098c3418d1f04e209cc191817d1e621e12191cb7116de07940f88cd51d760b1c0e9832304493aee0e5807f0361199e6cf80570ad2150c2a08b711b3215b42b78d9d1af616d42ac86671b2a3d0423687c30fae1ffc75d82631e6d3dde129829c9d773654357867e8ccf0cc41da84550cd63aec33382e50de53dd63e18f710cf13dce2b486349ec315c46ce4f478d0a159a3f2c0591e81153e6cb854f0aee3d1c353862f1b3e3d4c6b786cb0d8e36546ce862d1a9205742cc81891aba1f946bd8f611b1216841d085b69ec33d1c3178d9f1ea635bc6a4859900ae1b1c6ce862d0d9636543538f4108da3d843e1859d0fae366c3ff86f90cf11f965b88b6f065a00b4799843f1ede01543db86e31a3e1f5c3f287f30a96192c2df82350bce074c0e58329053209c413982c69ec3)) (q (ReplayFast.packedGroup 6 0x945338cd919a6327466887f30f5e3b6c3ce8cca94cf01a4793800d023e05045198001008200ec3fd802501aa294402f80a5194a35146a6807d0fe6078c05040a580be1e743df8f170142029403e81e9194d29466c68d470316356a519c0011e4e0034020803b0ff601a4403811f02460c3429580d5081208141e68a3319b2332c523c18b199928ce51989811aa235040f68a46946729440c581e91afe28cc6594a519aca356465381f114670f5c52347fb80d21ffc40787f100fa0dc42c587fd00ba047c091814104c6035405087fb1e2e07a44d8c77f02f9260665283d71a891fc63f88d8d071635e2407ccb3071632aa405c395071235fa403c5a506e120166b9837f1ad9200e66c837f19a520066ad837f1ac11ffe66c838b19a11ff66a6838b1a891fee6b0838b1ab11fe666b839519b11fde31386151b511fce1eb8ed68fe30dfc1ba8d7e8fdf00bc39a47eb8d7e1b1431c85668fd3135c26f84048faf1f5c6c5837f1b411f9e3f38d61030e35323f3c18f034235023f2c7e51b160dd46be47e587120df46bc47d1899a1f423f1cf1902f91f8628e8f0a8fbb33cc1bf8cee800f1d7c00347d7872a0df46c647d58b420dc23e8c4d108091f3e1c88f6e8f8f1b8474243e586620f923e1c59d0b6d1eee3648f4c8f5b1b6c76a47a58af63b7a09bc129026d050e0958142828f04ac0a346e78dae1b9a09cc129027104ee094813a867b0cb419e4343865a0d0a0a2c12b028905f60ae817c86c30cbc1b046fb8db21bea1b1c32f06c51dce3d687728e831e943a047518f4a1d423d0c7eb0f8d1e1e3f587868f2b200c3ca473990161ce23cbc80f0f2d1e7e3f487fc8ea7201c3a9472f900a1cba2a5c7e70a950a9e3d082a68e731e7c15340078e72001a39bc737000d1cbe39780068e831d04003427180be09c23dbc3331e491ec61c287e48f471b7c77d4479866e11e23cec0651de91c0e28f87028de71b6c37943a580e20e92074c13101d118e636f8638836305840d846fd8dba1bf2380c6dd0e0104fe096813e82f3057c0bc417582be05d20bbc15f02ed0d4e198835286b30cc41ac46f18db61bc2377c6db0ddd1bb636d86ec86e30ccc1b8443b866e10ea0b9c15f02e5052609781488deb1b6c37a435586620d521a8c33106a10156294805484e7169c139469f861e1a7a3c2c6dd1da11d8619887608f07017c0328cca87cb0f941aa41e38cf21eba0eec1dd055a078a3c0c4d108111dc67998e9b09591d9e03e80a28e67170c2f245458b02151235bc771054e1f743d146838f4a1e122a0c3cd07e100062a080011a92062c3fd45cf8c5a11cc13585ce8ccf1c544f146478b46170c2b345cf822219fc7b587668a83000461e81911a91116e1e68402889f3a4c18e424d865e0932205c45b089d0d061968340849b11bc1b0410988aa1322055c457098901563008ebc8003042461e87fb041200041b980550816150468f80711b2e042461e8547049a1b2c363807b008211946ca8d9d19e2110c6a485cf04c605ec789897101560c440fe82bb055a053c12f82988b9f01546cb8109187a09346a486c11b3e16647c0454180aa365c12686c71b3a1b046cf862d1a9216643658d950d4e102c000837300c211c4135867f10021e943b3866719e2042461e806b0a8d113622684e884e70ccc038848906e1042602a8d97081616840008373049a1b2c6ca83910e6501566cb840b0b420ccc00083731ade35240ae854100d60dc42358eb900aa365408486a70c8e15a42bd85790aee35ec6ce8d99065a10fc0c38d5d04e6367c31686830b3219fc3fc88070fc21ec43f7854b0686173c32246838066032c65742739a9235bc6cb86470af2367402a8d950af635ec21f8109081600041b985a10666150403583711d721a542a382728cf7141423142739b3a35bc678825d08ca08fc528410980aa36546b7840b1b2e00041b9854100d619ec6ce86b71ec6042202acd6f1a92102c6cb85a100020dcc199854100d60dc475c846b04e6367c2cc80550d4e1b146ce862d0cfe1fe440387ef0d5a151c6bd8cf1047e1d7202ac40b0a8201ac02a467b881600041b98d970b423dca323cd9708161684000859786e616da084c547021101566cb800106e6102c2d085b90af236746b782730a8e367c678825d00a9102e6cb8d89065e102c028824d0d4e165c61e80691a3e35242cd86471ade1b2c36086c71b2a367c6ce846f04d619ea323cd890816165c61e8d490b3605740338cd500d2347c028832f1b2e0994341859d0b3e366c6cf81f108e6191a341cd8900020dcc6cb86831b2a0ddc399cf691af51a0e2058597187a35240348d1f04ca36242cd824d0d4e01441978d970d7e1b146cf8d9d08e619ee316867f0d061ff22cbc24d1b1200046cb83851eba3652205cd8900020dcc6cb824d08161b2c399440b9b12102c2cb46478c8e05f22cbc0011b2a0ddc6bd8373070a1ab461e44d9879a13a2205cd6f049a1a9c6c4800106e6365c35f86c51b3e36742cb862d1eae30f42a38cf1047e1ab46bd875d0fda20143fb840b0b3a35246cd82671d75102e3628d9d047e362435f8d9f0b2e0cbc6a4806504ce057435f8d9f0d8a367431686a70ae21d743f887ed0fd220143f187810fee152c0be8ebb0cf616fc7b24407880e1364205475d8ae2111432547578282047a399cd95070a) (q (ReplayFast.packedGroup 6 0xd763588468867b18b4799867f0f3e1ed204fc07d07ae027a138c3030655017e02f827103da3dfa197c4dd09ce101206fc45d06b102962ab85e4814314ac0a4403b8076000406a8629199900ee06a803b000202946a080a11a960f043f840a1800203540528d410f92017c01d837301423454237835d0f7a1efc3a98f1701be0ee40648d45194a260403e8033010e083c05140df8002029406a87d681430dcc03480c901420ee43f840a1994a017c6a28981006612140a08f0719ce1104050833d0a923c02052c0010c521f2406a800100760dcc06f83c11abe0ee46ac879d0f7a3a74052832f0192329a197c03307ae1064252833c814b1f2406a800100760dcc0528d1701be0f046af846f0f3a1f0475784aa81bf00ec1b987c90f3a1efc78b805f01be07a4051818b00fa032465940df81aa173c00040a58f3a1ef40ae805f065e01a406480a5194e050403e8f07023e33a406f87ee8f93035401d80010f9235046a383ad0fe3189c6a647e78ade01f401981bb0fc7021c752833e8f93000401d80d50f9229441dc8d791ab61d640648cac8eb307a402e87588f930eb41d180c90b9e062c0f4805d1afe32cc3acc07d00660f5c05187590ea6085c04347c58a5e056a3abc59d1e9d10663ce87c908311cde220833c8e6b167c35c85b48e5f0f341f546b3861e0b1a356c5010dd912ae29884aa84a7094c22f40a1865a01f41eb80a10f5e0cf2050c6790e5e028406f875683c7110c256410d89fa13a2085c5051015027e05181e30679027601987f28077027406a8ccd0d5a3274665809f199200ec0c38ccf19a626cc239810d19b502763568c9d0076027c39b809d1a2a042c6a189b308e63554086c6c10b75042e4d9847308de101c6aa8d4b0b3a3c8c35f8d530d6626da04ec737013e00ec35680d50f3a1ef43e286830fc60324052810d1366166c0ae805f065e11cc085810f02fa07a404e8ca71ad21cd46a480330af63562086c09f00761ab406a87370fc60324052879d0f8a1a0c3df8f170f7a26cc5a1859b02ba017c197846f0216043c0be81e9013a355c6538d5f0e6a00cc08647e58ae20d023f1c79d0f7e3c5c02f8d1703d2028c03e80c919451cde3568c9d0e6d1ab63568ccb19b2035452347b788ae0d5a356c03b013e000435680d50192346c5288ced0f6e1f5e6a686271a811ede4d9846f08e620ac197805b0fca1e7405287bd0f8a043c085868302fa07a404e8ca71abe35a439a86c3005e00cc2628ce908ae3562356c06b100e035400087f70b9f188c6b0430d8a560c340a4403b807600042e78c9d146615ec68e45cf9006347c3ff40ab8d9616ea01dc7d7013e000401d80ab01aa0324356805b0e6e0dd42e786cb098e0564150829f04c61edc6558d5900fa35143eec59b03d21f8a3dbc22b1e5a15ec0fb8d4904be0aa413d45cf80021f5c01d80ab013e035406486ad0e6e0dd4197805b0b9e350c6a28ca51e5a15ec0fb807d1aa63b94673825d087a0384017823f01e6207c00345cf80021f5c01d80ab013e035406486ad0e6e0dd42e78cf1030e35622e7c32f00b6035479681f704ba1edc6ab8d6719d21acc11f898b0d7e173a3dbc15d00b607a40c38ca919d601f4070802f19aa028a2e7c59b1ace33a46b480e10b9d1cde06a80010c52356a356c6291a2d1486020857b06a9043602d8ca71ab201f4796857b03ee02846b38ee519d2042c21e802f1dc502ae01d87d7013e00043f8852100b61edc0ae87e50fce201406480d50d5a2004528807d03d2062c19780a31e2e1efc3bf836302fa11cc0868dab0e6e1b0c01780ab0fb91f9e06a87e68fcb16442cd8d8c8f6f351c1bf8d4c8d5b32cc1bf8cac8077027c000806b0f6e1f5440383710b161ab402d807b008200ec3fe880f00fa1f940f88d511b560e2c6c347e59b520e2c6c146ad8d5a33423ebc0010fae1fe466b8c9d06fa334a3ebc0010fca027c5b68d210fae26c42bd805b01aa03246778b6f00fa3524691837d1a96369c2cd81e908e6028c7be83629a4715ec6a4805b1a8e07a46918d931aa309ac3f14d498b3e1b042dc4d238b1616642dc86c11b252db60008d2101aa2db2690c7e51a3f010478d4d1d8f86101a68dcd151a46062c68b4cf19ada0dd46b54cef9abe0df46ad4ced8fce35cc6a1818b1aad335678b873699a3348c1c58d1a90170f341f647e58fca01ac3ea880b1afa0e2c6d04cb180fa1cd2657c5810a81327603587d496df32b41be8cb096db2db45b7837d1abe061c6a54c3d8a5a05225b8c51f0a7d2db66b6837d1ae126c6690837d1a391e0e5b58b6d09d11486691837f1a39027e00080691e4e003401280410076148408f81230282098c04f80d5136233343c18ccb0f3a166c3e28683042205f24d8c0a509091fee1eb833e890b017c6528d45130201f405087591e2e3a743df8485067d027e793800d00d2047c0a081230ff61f5401d80d51ab6334c656807d04c6351c5b7805d03d209d404f8d931e2e16644d8452180d21fec3ea8f27007a00ec020800d00021f9408f852101aa05440a784c70d961b1412e800116e20dd46b58ced1ab2361418d823f12fd2dc612e8001195a35e46778d6d1ab636441eb831b047e3c2c52b4b6f9a8e35b40c38d5a8a43135c2668521098e1304533c6c508cd28ce669837519a11fee51980011e4e0034020803b0ff6) (ReplayFast.packedGroup 6 0xf5615782c103be139c09884d502660f545dc8b2316522d8c1d983f107e60cc40118b7f0aba15540c2875317690ece5b181bd026204cc43e83d907b62ebc5d38331004615545bf83550766060c5774b29855e0b040ef8b2687ab0abc16081df19920f5415b81fd165206ec1088872964f04c40998b2687ab332415782c103be139c26a83fd07e20f54594cb1f02fe062c58e854916590f560988133037621f41ea83d91d662e340bf8000964f05dc0af8553004521f6098813310f621f401143d596520f641ea8b2696532ca41ed8bd6999b33340bf819515d533365af818915d1332e665819703162d7a665cb7502fe2e4a664c13102662e5c664802302be332a664c2af0582077c5cb8cc9199705fc5bc4873826204cc4398871004506e60dc8b1c9993154c0bb47ad8a0e0b943d6446988da11a47a04cc784a205d232ac0850271171e37085c709d10a8e08a81190045071e32a86630acd025e04b813e8387071c15181c29967393c644837b1cc532b66f58df107223152655c5090cb2328a652c47b0809328e17586f09367143c4d942058d1a14943804201840a0ad410040558d1a015264ec51f06263ab264dc36d1e152dbe16f8e9e96db160c0bb455f8ab2157a3c4c1f50f1207025a1c5291d9929462c18174948f1a3c3804a338352083c0e249b385d63a7a4d8c65b0de126061e880a701011f2e28082e90a3e0c3c74f87011d5a17643e5482b811a20aa101c1ab043e02bc3008313040520ae0448022903f0fb4407c58106ad201617488038a021bc23cdc79b0ef11f2e2d181048f27060c6dd47738ee61f2a153c22902f60a9c3c981f290030aec0ed47ff885e117a3d0c2b503b50f7604283dc8897112c2744239847207d21eec33b09ea1e841ee44f585a213d404280f102751e863d0876e8ffb01240b947fb8afa05d23fcc57d0fef00fc0bb47f3875a32723f2c51f0e011e7e22287e483c716241d783e480bf379c0f1805f193606240618e2283c7017c64d8de703c6060c3cf80491b5d1e7e0f18de700be326c0c1818d032236bc721879f1cfd078e6f3805f1936078c0c68e42805300a41c883408f830e7c1ab474f8b0e05d239dc589009a05da0f1c05f1936344c6f381e3032239fa256c5890f81078e6f3805f1936078c0c18dae83c7078c2ce805f193600a467180530afa1cec76e86a70d961b1c73d8e83088601dc3a5874f1d3a3abc79984ad1cbe14c43a98e788fe301243cf47ef8a521c0233ec0430cf91ede1cf87b68faf162402683588b9317240d84521861e1c0212ac04904aa14823e4c25102f11f06026835688f711ec23b84e88f7b14f426043e5808e0f923cfc57d0eb3093c0bc45758aea1fea3a9c3b10b6d0f4e2d083a11e41078e740805f1936078c3e08e7f0ea60f4c66380450eb11d4e004800d00161e7c3a98e5e8f3f017c64d857b1d661cec6d781991c851d4e1b985bb00be326c1bd83911cd239ec2d086cb0b6e390c2be81991b5d16561dd85b887a71f0473f802500be326c6f38183031a36bc721804d0092397c6898de70afa0f4c734859500be326c02b879e8cf31b2c1dd85ba87a7017c64d805707a601da226c5a10d963d821e9c5a10e961d2474e867907a6338c1fd8e7907ae113473d87378d9616d21e9c05f1936015c03e81f10145078e740805f19361cdc66381e30f920f4c6d7805f193615f439d8e43031a379a39dc3730e7602ac73d473b86e6017c64d83850eca39a21e9c05f0e76326a0f1c05f1936009c3eb8e6903c6338c02980770e961d4c3e4805f193601f43ac85a100be326c013857d02ee06cc04383d30f7a397c1eb8e790fc70e9c2db47bd87420d520f1c05f1936009c3e08e7f0f7a39e46f3818300ae06346d780771c8615f43a5874f02f23a74757824f04a2344c74187e30d4e1b2c73d853103c51f8e2d085b91ec60ea472f8f331cf51f0602f87c119351f5e02f859319351f2673f87c18322379a3dec7bd018e388a3dec05f193606246f345938b260164013879f8b9e0d7a39bc05f19361cdc3accdaf0e77060c6f3473780be326c6f381910312388c73f81cf0a91173e775807680bf03243cf80d51c46017c2e78e430e6e0edc6f3818b015639fa39bc0d51c46331c72f80bf19c61d646f345cf81aa388c0c38de686c711ac1b145218b0e05e202fc73700be01ac2908daf007e0eb403d43f5812a0fba001c03f0005017e06a805f0b9e39fa02fc3f51cd214846d78e7b00be0ddc1be8e5f1cf2107c3b0405f8e7614846d7857d07ea39a406a80c91c46331c03e805f0f863a022a4c57d02ed0fd63cf8e690a9214846d7803f01aa388c20783c30afa379c0bc83f5030e390a1fac5491cbe0dcc2908daf1cf63b041278e831a2615c401b83f48e7702fc671454981aa388c1dc8548864710bc19145218192035c3de81651cf603547118cc703ba06dc29080d51c461ef41dc873a8a4339e44ac839506fa39fc734857b0a42124c28285408f7b397c01c85751cf6035471180bf01ae03246718e79198e0e240db83d700fa1f8a3cfc0d71cf10d0622083408e77065c73f45498a9239fa39bce7f01aa173e71185498316379a255c58902f112162c4817688d31cec3e0445d807e05ca229c52309150fd62208f5906810fbe1f784d107e9113601b8736849b114c226406380c6093220cc64f0acd)))) (q (q (ReplayFast.packedGroup 6 0xbc44a800701e51f3e57780c50582002415787bf83be166e2a48ccc86c70d6c56c807d01362bbc0628051025e2bac03981e90b361f7405182631e2e04843df83628c6b1a3424543b38d8218d2062c03101ae03120dbc333080500c63f382af05821fac0ec80c5006206e40db8b291996170c27382af09ba13542bb84a71db2179c202849300c63d8a0dbc03107660adc16081fd0f9e0abc3f581d9018a06e409684d5155a15542b18871109206dc0428b6b11223b6424988cf19952ab60628aad156304c409983310082008a556c03105820abc3f581d90372139c26e84d507da332c253840887671fac1d98030919f3d8c03185e68fd70314273813109ba04cc0af803f00460ccc20287e7817e03123e7c35b018a139c26e80bf0809031606287cf15fe00c40c48b8c8fc702bc06e47cf8c5200c23d8cbe70e922f443cf8cc718551d265bd8bd10fe22d521fec12d025e056a1b0c577057a138c2e187570ace1b1c360863884a7193c37840c58062094c1fe80c506c2139c26e87490b4210323a4c0c506c206e42bb87e309ce1374206436183720d843d885770e923d423dcc7b9070a0dec5ed47b997a60e445f647b184a600c41fec7b1160d0d86129803106c20ff43d8c18917250ff62ce81b90b86137415b87b10e020b0415b860307fa07f23d8c59d03720abc16081d90b0616d42ce81b90b860abc16081d90b06135435c86f10f9e17923a4c59d0f9d0d86018825303720abc16081d90b061d2409981311d66057c57b8b070b3a0fe457d836116061ee4011804915c216d422086a715d601943d88b0315f611a458b47b987f22bac008836116062bec2ce858309ba138c2da81790f622c5c245846d0436061c467829715e51ec6360874b830e2bca1b0c59d0b060d823a4c13302623acc1b983f90e921f0c583474986e61d241bd87c317e11d261b987c317bd15d62c085748c57139c26e84028bdf11ac08f45cf832e2ba22cbc04b0bdd15d61f18f5084a700c40d182528a9f04c4096804901f9094e0c58aea80b304c409684d509c603f412980fa806301640188bb501ae2bbc0c88b7e80f316041d783e306a901665d780310c462ed2018cb230372139c09884d5026601e411f803100460cc45d38059175e0fb41eb854f176615842bb82af09aa179437886c50b69153e24b8baf09ba135429f853111cd01665918133026201e40188023047e06e42bb854f0b6e16d41998bab077e2bbc02c8331174e2ecc1bb80330e91153e2bb8361877616da018c079047e06e42bb82c1055e13540af856303b200c45d983610776179c79186f086c300c45d982af0582057c0ec856300f206e42bb84e709aa0d841f685e886c3057c5b182af057a07dc1da8b4906ae11545e0825f04822082031c6590de100c603c823f037215dc2a78aef00622eac1d685b6806301e411f81b90aee165c24b854f15de2c8c0af8b6300622dfc03c823f037215dc03187af03022e8c1b08ba70aea3ccc5d78bc1077e3c821b0c23f09aa138c78683b90d8e0d5c2a3846280c72dfc032859b02be2d8c098812f1db6018c7a0836116b22f0c235812704ea06045d1454f82be1ee211fc1310266153a03cc1b9004a2c745d3807915de08fc5d983910c561d2c2d0859f16fe2eac5e180570b9e1ec23a5caef174e2ecc1c885770b6e16d41d38bab00b21d2603b83910e961d2474e8edb1e961ec45e086b917851f3e20d85b68c572c745d3807915de08fc5d9800f002206e42bb8ed90fce1fac2e187570ace1794353862b0dc6193c5e085710f9d1fae5de8611175d08fe03c8aef001e00440dc84e709ba08fc5d78aad07521fac2ce84028fd715dc15e84e30c222ef42e187eb0ead2ab603c8aef037208fc78a87e789ce13742ce85a1080508fe33c8ba3031a2dfa03ccb1d037215dc01e807917660f042db85bb0b3a08fa03ccba7007a2d2459184d509c6125c22084610fce2ebc76c83d7071201e455647e7892e15dc26e84e3077e16dc2d0859f17562f0c245837708da2ac22cac5770b2908fe5de8b49174e0abc26e82b709aa0af427186c50d7e1b2c5e084671d5a2f0c5d1825b088a1be411f8a6a8ea32d8c3a88aee83771bc42f541b983721f9c0dd8ba7163b0104577804d0f732d8c3a8c18316fd06ee3f38b23177206e401282af0582077c2b783db037606f45b1803f00922bbc5a487b917660e443a880288f7300fc5778025163a1ee41c987fb17692c7601f8aef00920abc15e8171163e0e4c1bd8bb5175616842268b1d04b52c7e01f8aef004a1ee619f87518f721d4403b805716fd2c761b983911e462eca0ddc4d509ce0ce41f987e716462ee415782c103be06ea43ec4dd08091f9e30f81b90fce2c2c01f8b7902fe2e5a439c0d718011f9e30f875383122e5a1ecc3db0fcd0ec61d8840287ab0f54026804115d10f5657b803f16d10ece58e817f163d06ee1ed895a83730abc16081df164e0f5415782c103be0adc1d9875303fe06e443981bb07b2308c0f58b9687b321cc43e83d907b62cb460281eb17192cb6098813308462cd4011855506aa2cb259ac331165b182c5f341bb90e62cd40f58b1e837306ec0dc8b308ea7139c26a8752837706dc0dd8b7896532ca40f681e917352ca627384dd09aa138c59b81eb16810ece15782c103be139c26a8bb916460ecc3a9c41f07e1) (q (ReplayFast.packedGroup 6 0xaf40af83ad03a2012400881750bce0d840e3825a804b00d42bb8133173608fc60a8c2d030606341d681d106822f443a4802502ea2f9c6638235072230ac3d8862d0d561faa01ac46902662c0c2bb82b709aa0af42718aeb00722b9405a8ae1006a2bcc2268277030209941d6834107aa11842208994806b2b9457080e116062bac030815d0b52082409684dd056e0af4271812f04fa0ecc247827b162e09ac23889f1022222e45088763065229cc16782f3063a1eac3c380c3019e069c56e8ad9006a32c205ac46900722b945758133160615dc16084dd056e0af42718059089a0ecc247827b162e1664135847102ca166c3e78b0f0e0a29f42f98a43016a081a0b2c4690aee0ecc58b8133160600940258af702ca0cf453c8f771ded00e62348aeb049200e4226805980920eb201cc46902662c0c2bb813109ba138c09783b30fe22c5c57485990762098c1ae8af700b2059401c8009023e11ac24585a10b6a0cf635386c7067a2c4a1aec26308d215dc1d98b170b321fc45748b03026204b4025835d01fa03ec5898ef7087a08d42b9862d0c961fb47b682930cfe3d8c2368afa87631374271812f1d560484038848a849311a40998b030aee0abc26e82b709aa0af42718ae104920d042268ae907660d7412f8b1308c6110c12087010de229ac3848a6886bb139c26e86c707a616ec3ab83b0868301341d6424988d22b840998b030aee1354271846115ee11040b28249068211341d680090e6a2bcc5758131056e0af40978279162e049c133859908d60d721a0c469160615dc26e82b709c60ecc3638b170b6a1d5c2d08b0f0e0a2bec245846d0df22b12124c16508d204cc5818ae1088200dc1968aeb02ba15dc58985711e661ebc3da8ef303720ecc58b85991dee18b43ae86450e62090437185bf0ea62ba20dcc469055e0af4226825b03a21fea0b2c46902662c0c1b98377090a2bea014c03d026611a4098812f091a21f40b28583075a07440248cc7001200940268175046a00a41ea8b0716062b84589856b071e0d0435a87b50ebe3bcc124875d15ca18b40dc8b1680531cf435884a917262d3c60e8bdf00ae15c41c88681005112a6098812f03221f745a38b9f16ae2e147a586b50f6a3abc2f784a88e7b30340c88b908d631ac45a78c1d17be15c439e46b183221f745a38b9f170a1ac47a5473d80521ac67518248891b11a4358413388d2139c15784d5057a036c09987bb0b060eb40e88049008a01340ba83ed04b61ac424686c50e791ac63588b0715d6063c57947bb82661d96234844d8f922ba4575818115e504ce09980db0eca15dc22687cf0c551d960998009075a21f211fcb9b03062dea0ddc00103062e32099c0db02620abc26a81330eca08fc1d681d11d66331c43981ba847f1d9406d8469055e135443e86cb0b7616d41da85590aae08fc43985e90bca075402787bb0de121f6234874c8ecb11a42bb85830e9b1d943a68b0690e7139c26a808f07d91fae39f875c8ea707442f346b18d621d4a3e4c7c9033206345af47c99706060c5b347658eca2e4c0c18b748ecb06440ce8b5e8ea72f240c88b828e9b2bac0c28ae88d6306940c68b9283af160c0eb81768b3704c409988b71176008a246c5770bd112162bb876488df03f412f446981aa035c234803181ae0324018446989ce1374033859a875b07445b6427589c6135423084dd020e12345c88b89170a2d1c2378441139106e613a811c81471ac4234405381a20fca01ec05317722e5c1d6803d10e5014e01e80db180100f6029803d01922cc2029cb0b00a6028c5bc4053807a2cc420784e7026204b426a8133008a2e5c0298eb307d602640e78bb9037202e41d6c189161506e601e8b310266011420784e70262014c0af8023066621f2029c053081e139c26e8405007a2cc40dc80bd177106e603387531615014e0358b0b172e00f4598840f00a6073c0c48bb880a70114273812d09aa04cc04c848507d500f65cb8053161606245dc803d01862cf2051c183172d014e01e8b3d010606e201ec03d081e139c0298b0b09ba026c20283ad0c46305a01ec40f09ce135404183f100a62c2c26e809b080a028c5f183d700d60ccc2048b9702620abc15e84e302661d34011803d007e2d4c5bc8185182e1f0c2bc8c2704be119c120844514c11d362aa88db0f860e2c60b40a380d6010455883a30aaa0d5203bc7c902f2093c2314053972e009c029807d0136103c27384dd031a1fac0c48183179a2ee45bc857d119e028c78b874d081216742db837300ed233e20782af09ba0adc26a81f118463b7436086cb1d3e14fc3808c110a6222561948ec48fd72e5c0c88c168373019c06081b88fcf2ef40c48b9a8fbb0e4c1cd8bda8f7f1efc5bf81a317251efe0c481911769166e035840486c7067c5c14007818a00245778363055e0b043df8363018a001c56e806f00da15dc5758aef05820adc0c38af30f9e2c3c0ff81eb0766166a3e7c017003216741b0474b8aee1f0a1b1caeb06c62bba2cdcae515d62bec26e82b7057a138c58b827b092a11cc1358a42800f2bbc575800706c7062c583400795de03141b18afb00e20adc04d82c103fa2bac0f4874b02ba2b9456c807d00a2002415787cf0aee166c0ec800702f11d2e3a58aea800f08d426a84e3089a1fc41288b0315c2118c589844301c2) (ReplayFast.packedGroup 6 0x3c409b447185f211c2255c04d0955145e3b68795048509be087851704de1e6c0a2464d93320a044c442459d320912324c3370662117a2fbc71713bd150e32685430c9112a62fb84a88b370b942cd86f48ff73b4c3fd48b784b6012412c48958b361bba20dc61716191036204840d083609ca440c79b04d91fee12b87fb02ed21f62c185e68bff19dc37d45f98bf217fc2b346898aae179a32ac1170226008a2b9c6df0ae517be17289b08b9319542f78aa280ff01fc2e4447588ea1a22349c50b0de6175c3d040978a1a0b8c04b468995aa1a24551447588ea1c343494873886e13a2400c30f148d1fee12b858704b51fae038812288eb11d4552459b84b2160c2cd47e78b4e100a0e2c5eb03891f762ea8cc48f9f14141f547c985ee0bfc54147bf8e1e28223ddc1c7168506fe2f581be8337066c6dd47b7989230dc0cd8c4e8f6304a435b446189c2134c230476f8ede1e340e147ab8cea1e4e21683618a2e0d820e3c5f5038d1e0e3c18d610f26317a3c1c783032206746a047a18db60a4c3c2852d0b4619f23cfc7a106551e1e38789de8f0730e40c28c468ec70d643eb804703b11d7e182821d06551d7638789da891b14a475687010bea12320e3c5fb038d1d4e17086630bbe1bba3a8c5f313d91d260cf81a30312372239ec4350d0e19442dc44e386f231f2034c06909c51cde05880a08e6b1c4c57a81a116111c4e5788ba5034a2eda206c3cd08191c160bd82891b651bfe1b2852308051be62da8edd0b3e1bfa35ac71b1429069e294823f034e3ab2358cecb13b91abe38489128d571c6c525469d8dca31b234cc71b14fd1a4e3838aa08a131a3c14940f98a1203e2345c50d0a81195639186548d131c4c56841258d1e049437846818cb60f5233fc367078919f674881048cab1ca45684647856a0782322c365080d18ae0b1822c8bfb0b840b6865d04b117c634787ee8167174c0d481c0816302cc05845ef8e362a8204bc0f7012d17ae3c6876e81eb03d407b8022816302c40114443896e110a2e7c17b050a36ca2dfc9d3021e25222dcc22f0c71166e12c825b009205da2ccc87f1102159a2cac5d31461164e11786511d7d08b61168022891b1a742464549808a15222b9c22f058d11b60878142836f11b412f40f3866a06da002c00501e5137617084dc8a9f3a2c18e4521808e0d6200dc01b0245139e319856689c7019c09e44dd83b6091e12382c6897b14b418a870481f303e409f44a98bfa159a246c6990acd121620d8ece88eb1c7c5694471821e145c0a2446d85760782234c6890d26159a226c5230811110e1b28490861b0f3418642c18a220b02205c3810b250f9e16b83b2873b14741ce43638a3a0d8a13ac2e504e908fe294823e83af13fc0eb4037806e1e7a1f0c04b0f6d037e2c280de87ab143c65143d386123b343238700876713e432a43b189f2113c32a43a78a3e14821cec3cd083a1022186ccaf07d9046e08d830c86c713fc20e853e86c311d40a2435d8812134429f433d8136051a160c4991d1d0a4e29683150e0109d632d86ee84930b844008258847f17ec34586fc83af0f3420e83f08377012c205880e8373178c37941a78bea159a0b2c68b1e8d04f618a8c3c82670f841f384e88087010c09e8f550cf9037e02580de822314141e6832281c3106c78540c7856e3ab205ac4dd056e1c02030c39d004b0f8c3b04007807a009403087bf00c211a40038aef160e00e42e7406188d200d401c8007016a01842bb83b280c3031c01a803908d2001c0308bc303122e82063c469006a00e400380c5016a1f3c062807109ce1374036840c80c311a401a8039000e01845ac818916ad018601a803908d2001c27384dd00c216842ce80b5018e19e420140c789aa138c01a84690072001c03080b50fe215dc062800902f2094423182b709ba167438287e70b420abc37886f9018e203c3dc89ba818f16742d085570aee1794214862a80c300d401c80c5001215242bb8179003211a4003815f09ba0adc26a82bd09c6018424780c70fe21f3c128870108c618e42b385db1e2a16d43eb82930fce1be4070806f04ea06241358bab08e629f2070c0c500e60e9c06e40c7806a00e42348007016b02d41b18b7e816b06240c68ba280c300d401c80c5001215dc0bc84e709ba01843ab85b90b2a0ea4201406180c20abc15e86c504b63c5425e854e80c315dc39b4039808a075a01ac469005333343a84025807a11a427384dd056e13542718133005215dc01a8039004a17c43828061089a02d406386c70b6a1684245811103061e0c0708b7c82230adc26e85f10e0a2e845c480e188da1be435740c7826600d40308469089a0adc26e8039004a17c438282af09aa1bc406380db0375031e05a84dd09aa103c298853f112902d65c8818316e5018615b8039004a17c42bb82c1055e13541d681d1009201141a0817500c206e405a85b5052e089437882070bd6031c76c40b58aee0abc26a85570de2179a030c57703a205d41d68341008a01842ab85e70bd2196c76c841b0b7501862bb81d102ea0eb41a080451e2a16d432d85eb08363b6201cc57708d2167c1d985b5089a1ae41d68049037100962bb846909ce0abc26e82b709aa00942e1859d0eae3c5401c844d0d8e1c0437886030bca179c0fc841b03aa10141d0880a807316742e18577055e))) (q (ReplayFast.packedGroup 6 0x1d461c98e4c8e9316040274735895a073c1f745798e6a067c0d18bca84df15e413746b58d6a395c1bd8e668e8f05840ed47418d6a31cc37dc37918fd1ad61c383931c911ace6f88c5d0332357a358c5830bd9098617180f50c56098234cc5cd000d1a4e62d818d1b6d19362bd83568be3273c24c89d68b7f13cc27784ed13fd06de02681b68b57357c6dc818318b915e63a485790316068462445798e92313c0c38c688ab3142c1f545218a4231340bf8c3e8a4306540c48d4a8a33023c01144fb84560c3c13b44a18aaa158c2f644518b061fda225c4f109e613bc50243b388a2112a180ce611cd60e1c64342ff8b020d4217dc5810a410a9e3ba814484970a9c25084a51391091e125824685ab1b7411586b285930b2417d82d5030a06743db42fb859206940c787b685ab30ec0c88d4285930b2416a818103321eda16acdc9030631a2164cd731a9a063462041b785c2011c02581b6854f275424c89cc84df09bc6d98dbb034a311a137c26f18be063c62a426f832206346f9426d86e2156421d422d9d2a08b416341478a26051a130c13f0046133c074401b934a12944d540138026006a120c79b1dda11c20a1c2fd0256050a11dc3cd012a107c75b4227862a1a4a0e0c5070f9105ce04285d50ede0f9a09dc23f0a5204ec2eb85ca8277106450a810b85521c02059c0850baa0eca005c98902a607047538309021614a476685f5029e1c0433786dd00160b6c111832b04fa0a7413082050d8216fc507826f042234946998b590c2e061474a8d351a2e160c0b2400b8016070475385291d9a17d42fd814f15a6042c1848701053a04ec34b822705920b7c34c82fb041205cc52680b2844f0a74326894904da0c2438086dd05fe2a8c2bc8e950cfa141c07f874110c905ce12089dc82770a7432683090dba04842df86b105be04ec195400b83823a9c2948ecd0bea053c184810b0e021b74102866f0c9a04842df8a0f0422002c19383251a61002e337864d141e04842df864d042204ec1958b591a4a1b040058d3302e6290209dc32901aa2d6c6938c350016060c0b98d188217054c0e0852910023a9c76685f50bf60c2438086dd02160b6c11186b10dc60bfc2bc8a4f0cfa141c07f874113b616ac681821112e9042e0e085291002089c16f86b0816728e45258a09148a242c4848ad103520bf405985670dae174c27d878f0f1a1e243a3880d05aa08ec321813b158e020c0428abd083e0d340854227838214a476685f50bf6200418487010d3e1b7445d86b105fe2a8c2bc8e950cfa141c07f87410986089c2d58cf31a22059c51b849d1469089e5228227065233aa0fdc57f0bd107060a9898913be07ec16d82a71d8e07041808305015e3b9a180c975042205ec38789db00c603fc3a08cf8838307044cc41fb854e07040a781fb060a3b1c16f8aa306560a7403180ff0e8225840b3821719d107ee0fd8211042e2862153c1c1029e0824111822103f707ec4ef82a713ce27cc4f581f313d90a9e4ba86d915a617cc4b082d303520a9c4cc41c18382262217fc4d51422001a0e0cec703821e1c113ca8313b507064ef822104460824181814f15a61b6417f89e713da27ac3a883010a3206a40b382d10e12282c16f85f103821e243c58227052a1efa17fc2210446053c5698aa1129225844ba851903520bfc14a875c85ff17cc16f82d306060bfc387879b13b6018c4e546ab883e202a28bc0f10a2e1e6a34cc6b5142d0bee19582db129209b64ee86ab04833b2434c8961041e06a4169812b05ee08a436b84fb0ba607d43c4876910120b541208e8c83df190412241439d121e5c0fa814303de09b20f9c5f30a3204ac11482fb0db2083c37381a910221ddc3c886fb14f207ca17fc2ff0db21da43b5822703e908ce0b38a5a8017002c00681b1046529165368167147129060c28d16941f29045078a4515b22922526c71b149916fe2df8998917f0c243f748a98b0e19a244cc3150a12081409144e79d22139c274486599f634140c28cea823f058c00f8017023e09ea3a7c5df0cae1bba137c8651152226445f88ff05fa09ba37cc74f14a21bb2349c12f0dba3a54349457986120b7c37c85790aee1bba137c22904dd2b661148ad585f209ba569c1290256279a562c50708bd145617d8514956303243c14aad82f633ea3a0c74112652a8e3a78a510ddd2a8638489dc8d2b1a5408f4a8385be290e1818a4294ff08a41224a7d85be018a53cc26b028929ce3438435091529ae2d38ee0844f204437d866f044d1b9e0d482d10e710b5616a86e694673a5c2e18a328b2b17442ca425385d2094a2a7c27f0a9d293e74a82e912191e8e2c185e4848b0b4c122879a8f430c5436e812f1d2a1e8474f44b18d1a12c23d0c5d90f411e0626687808bff10e431c42bd857a1e8a28ac5150bfd06e617481b8948f0a741954a43852a0caa031c50700c5089e1138278848b03c41224a338a9a180a258c4b11e5d28560b288db8a16236a508c5cd16dd280e28386f093e30b7c37848db8bba195c37644198a161bcc37885d70bba1062467c5a10acd1f2632c86ec8e8303c44e543b3946617ac1d946b784521adc1d945f18b9a17543798a0283f71f2452282fb149d06d618785f080ff07ec03f40ef836a07d2076c0ed01de1d0245dc989051e276a45ccc55030636ca3cdc2d309ee) (q (ReplayFast.packedGroup 6 0x38bc5e78e37087e1fcc3468483090e0fdc54c810d154905a637286071c7239141fc8e3081a71a744e440cb819605cc01589ac819705cc021857b0aee1b0435f821b0196034c0b481bd050a287c3478717147d06f66f58df11bea06f430383771bee0fe46f6416981a6086c0b980430af615dc2be86c10d721afc12481dd046605a40668cac82d315dc06986b90afa1b04124817302d108ce10d8169037b37d430e8dee81a7032c0b980430af615dc2be86c10d721afc4b280db01aa1cb40698233082606f41fa8abe837b20345058ab9037a00b2119c9591c4a0e4463241bd8c3a08f44ac40d385160a140de880d141608cc38b80d30d1e1a3453a8a7b0826126c4ac423394d217f453b41bd94de17f4540416985160a1452987170d1e034e145828514e217f454240cb843605cc021857b0aee15f436086b90d7e032c0698169046617541a1872d03790d0e5048ab901b6282a119c0d501b6281420b8413037a28245058ab8837b2b2445d8abe82d3010c2bd85770ad21b0435c86bf0d4e05a46fa81811b7905a60b481670baa06f42a182330c3a385c1a18dfe8a8732b40cc8c5718c20d0e1a1873f0a8508ce1198deb030236d2119c3430f6a3bcc2a180cd1975034e10d879f01a6358c6ac86070c3a0ddc6b2800107f2356a069c2331b020e241c8800101b2310a065c21b008615ec2bb857d0d721afc065861f01a61e7e6d182331abd187e6c08d590467187406d800081a7086c1c8843f188a03546b340cb8d7e1ae436085770af6010c10d80d3030206642be80cb1b72035430f40cb819608cc6da8389087e035c70b423398ae10fc63040cb81b6032c1c4843f01aa3232065c233037a187466080cb18e108ce06a8c7681a708cc4f780d3047a18741c48e2881a7034c06c81bd0f3e0e4471449ef9bf210fc6f540d381a6036465e83910f3d08f671c843f1c4908ce71d8df1037a187465f80d31c6505ce021802b0af615dc2be86c10d721afc4d98275038217fc46d86ed0a0205cc10d8233047a1cb44f7828b143127be4f78a63010a104c19d85d5198639440698e04847b08f43968a64847b0a2c0b38d750baa1cb455b423384661cb451a423384661cb45184233843608cc145872d143908ce19d8e271bd6128c38b82251d4e28f20b9c173143628945148a2309460cec72d8e27047a35f20b9c2170466296454789f702ce05ca119c2170466175452b8a9302ce128c6af8715044a3a9c54b423384660cec52b8a9302ce128c6d142339cb236042518232808700ac2bb857d0b621ae450a8a2d151a26cc13a81c10bfe1bbc46d89f514aa2a245108a8701e2059c04285d519ea010c65a4a2d8d7e1ae436085b10afa15dc2bd8a15146e1cb414589b9038217fc3768501156628b450cc167143128de3968a3714be1ab452e4a3784ea26e250ccd771ad610fc6b84a15805616c439189a08bfb08ac2fe47cf8f9e36040cc8c7693db38ac3728e2893d727ac71d479f98c610fc636405389fa117a015c6bf0d721b042d8857d0aee15ec01580528d670604625461f987e060462640538f2226e43cf879100a6187c0ac89ed0d66085c4b249ed90ca036c4ac841708262afa4acc001190e0664719461f81ae05643cf879101aa25643ff89ed082e383c30f8e6c93db28ec5378abf02ce104c00040538f3e1e444b289ed042e1e440ac815313ba24dc2518173139e014c4e249ed8f22059c0a9898d126e1ffc16b822110ca25e405989c493cf27b40c089e68f9f1b9463c8d85033238aa029ca0f0a0a014c3e74a1184420caa507c4df09a2117a505c4fd08be135c29f4a05800238dc0cc8c8a921728146d647ff85b21e24195402d939200b40cc818d1a9d00b66ba81831b9500ae2bd85770afa1b0435c86a7121600b43ff802b1392256606b80c907dd1ffe016890b0af615dc2be85b10d721afc3ff48bb8a0a117c26f87cf01a60fca3ffc5d3117628244ac8961093e128c4af87ff12b92826215880c8b2b1b946368c450302314a016c5770afa1b0401681590e4216543cfc2230f3d281672081811bc91dc671481811b9d00b635c86c10afa16c42bb857b12161a9c01589c901ae056406a80c90e4200b43148001032638da016ce13197238141eb8389155d00ae0158d811b5a1c841c8802d0ee100ae0cc802b1c5239041c887210ee127266218c6b030231423b8c43f0ee1242e2bb857d0d821ae435f89c9121627ce4f589ed033220424f6c6e51b4927ae3728e3c93cf1b946f049c98aee15f436086bf1b4638ec4c4c1811bbd242e30f86e50c3a39bc06c8e1a91df368c0cc8e3a8f3f0b6c3cf48bb812a088c0ee486581b6033c1f7481199261b9464a47cd8f9a14ca406c4ff1e6a14fa3ffc5050ffd1e4616f86ee8f1b177433086f4880f1e44203474f8f1a0e4c1c38dfc8bff0ba43a7446d85f211b2118c2310bfd20262918ca487630b5c1d842e385c603d4315825e8b57065c0bf8dd68a4314842d5479788fe1e5a3fbcc73071632423e4c49f094623ba3dfc4db08091ede22a825a8f2f01c41b84791889a0dc217dc3e905f51e3e0c18dd68f1b380c1bd8e0a836f06dc1a946fb8d6a31cc37d8c908f17317c62b837918b11e2615982a904b11d1e0af87468eeb143c37a476f8f06091c5db8af10e2706445c045798af21c4a3aec4db09ca100a07cc2e301f1) (ReplayFast.packedGroup 6 0xd6c3ae802506b605f2124c6e511f105f6370859d09ca136c36e8248817b00941ad86e109ca136c36e817d017a1674124c60302ef02bc20240bd81da009402d82330672306405e8621176d02f61198c190ade000c5ca8177017a092459743398672009402d823306b6139426d86191732064458680c108090ce6012805b046603b41ad800302e20ce404e87af1db61e7430c8b9886730ce419f8b81034602e4576433f8322062c05c8af086732c940c58b2084c702f420242499eb20332119c6e10db61e8a076c02500b61b8436d80ed17c215f411985e517c908ce0768be1004a2f641ad86e109ca136c36e86090c422fa45d481f98b3a180c0fc840482fb0d6c012875c82ef0d6c0b8c4e50f7d03b60128bd900b603b45d481690c322f920b4c6e10db6160c0e885ec81db062c5c340e98b3a1d72066c033067d019e0648b3280c30944230866c80a3062c57640498c4a2efa021cb0d07ea2bc2013c0490eb1009621180030dba1b6c4dd87091371001616182b100a1000e1b98003004a15f401387c3000a2c4402186071619010e37086db0bc900161b980270ec20014012857d0f861b8436d837b17d217943038be4800b000c1b980270ec20014012823d15fa2f541c68beb049219e40304027804a0dcc27284d3004e12b403383f500860fca033c025000600141b98027095a08f402d853d00ce1b2c264405b89ca134c1f6803907d5009e0138025009215f40bb80950006001402d8027004a01243f884e509a60fcc1d680678492019c0668af1030e2bd2066c37b03122ea2033cafd00c306345e2405b804e00943f8825506e605cc0fb859f0da216ea013c02506e616ec0128003000a134c27080270956299c11e40278562134c15f84e10cbe118c365825a804b0094001800502d22c245f9838507020d0c0138bfe804b0014001806106e60b0c158805b047a1cec3b08095004a036c0ef40619dd22c041c38bea80b700140018ee900b60e1c1bc8af9004e2c0202dc00500063ba457e8beb07262f54013c0db004d014606680d903bd000e001806709b6001427280d7080901160298760804f01e439d400586e6001478e8050800b011410383730b5a2f842558761172a015c1a08053183200142b68027183d015e1038b9503122eda029c4e509a60d0402983f0800b16b4103804517c22e541b984ad0ec212ac002802700ae307a013c251004d015e270863b0cf6093c013c18d179500162d68207008a2f842c4837307ca2cbc01381730b4a306c0308c190b82057c5ca815d09b60ccc26986e109ca0b145358c21095a10f42c584ab046a08cc22a8b51183e18b402b864b0fda1fd439887430009015e3548c2080a3011457c81730b4a2c441038b0900a218345804051808a2be41b981730b4a2c4439d8589040e2c2416182b100c20f941fb81de808b0ccc37086df02be01142b3836f02be1b7c3708333008a159c2d2805707260dcc0288aed16220fdc02d407195da016e0c58af080a3057c19982c3057e138401f81771e4e151c074802310562602022c05707160e3c1c98373008a3c7458040458b0e160c2b5832d05720afc1fd804500a201c40358ae715da2c145868b1515be16441fc8b110b8207c402d8b190a8609dc1f0405b82ba18b4135854b0d0605f2022c54d07f6161c2c1856b065a0ce427282b109a613841b883f904c600fc024804502e22c145868b1515be2c445718467027e2b6c1f9879708fa16342e0844507b601f45738b1913fe298446f805b0c5a03b42a5426387f2160c03d8b0d0c0a2c4202bc20700ae2c241b98f1c840f057c2be848680af0e441c6837317fe303c2b4805704c62d742a18c21172a09ac16182b907f20fec60d8207167607c44b542638a860ae415f827a80af150c61081e3183e18b42b8832d067201c41d2847f100e162c1fd8b9518362cec0ae805703e21654131817d0efa1dfc7948f170b82306401c8767165d165626984e11d6a119c3de4569979606345ca43e18dbe1b742d383e08a9312b422b87b68a871b7c36e86c30b4e11f43504079809a0b0c158807883c71b7c36d82510d9222a203cc1e300f2077a243c6e10dbe0ccc4674483831e2e6220bc7b709590cfe1ed833e87eb1b8436d83f487ef1b8436d8605161a0fd60e8887c87c311f43524343981e0e1c582424995da2e2c1bd8b86847b08f45828bef06f62f7211ec23d15f20e145ea423d86ee0e4457e42338b120f820decb8f00ca2faa0b9c6e10dbe057c19885890acd05a65f98be106f62c220a1c2f3059608a418e81430f4d043617285011361034e184870081970f347584053839e1cea021c1cf0a9100ae021857b0aee15f436086b90d7e032c069802b0f9e014c1c885951391014e4f988ef102100ae06980cb0aee15f435c86bf0056279c4c48da28057034c065857b0aee15f436086b90056014c3b88d8080a71b946c281811ba100ae06587230e121c840698173008615f435c837700a61744372802b1b2206046e9402b80561afc3f9868d1d8a0d8c54b40538aee15f436086b91216010c1bb838901961c8c384872101a605cc2bb857d087e014c6c781931c1a03647324053805615ec35c86bf0fe61a342418ec500a62a62069c0cb0e461ae4360857d0aee15ec06586bf13d6010c4f6839101a60ddc1c4802b0e421c240b480071c82))))) (q (q (q (ReplayFast.packedGroup 6 0x31d203bc7c911fe126c479407586660cdc229407191c6174448240678a46013438a88fc80a714a4026403786620ccc11e8067006e01c41bb838515ee014a038c067006e0cc4199823d00e22bec029407180ce00dc1988333047a1ee4029406786620ccc11e806700e2014e19a833700a501c6199833100e231cc63f8375190d01c6199833100e20e041c68e4880e30ccc1988e4d06f63982033c33306621ee458140618a3a03ca029c53b0a6e13a201bc03706660cc402940578726138a029c05118de0df4638405187120ddc63e4037872200da026c333066e18d2024c5050c91011619983350a5602b42024043882a23a201cc6dd0a3e3a4201bc33306620e5c1c28e46806715342ab85e8804f1d3c3c540259d3e26cc280815a800b14044f84003800a00cc0128027178e000c21e87d700a62ec401c81a117fd000e0128033004e2f1c01b8bfd000a05cc001804317fe081c2cf8beb037a028c6054043806600940e78027806e00cc01280050956162426984e104a2009c23187d700a600e40438bfe807300940218004806f001425582b1057e00dc01c83af0a9100e6022803300722ffa022c037000a12ac15882bf076a07dc20b40398066011401c8c08808b00dc0198bc7000a3cb419f40398b5200dc00284ab0b120ac415f863b04b6115c3eb8ee500a615e201bc033000a1cec01b807900722ffc1da80aa807300cc002873b006e01e40434037800a0d040228039006e012406c841a8093001402280390682030402286170071011600283b50cf2011201cc03301b62ffa01bc00500662e3c02283b703222c02019c033081e00dc05f8170806f00141d18f1c806718740028039009a00cc01b820700ae0d0460c4037800a2fd41a0817d175900ce0268005007218740198bf5068206ca019c049081e0014019804500a60e7c01b87d6806700142d48033009b001401c861d161a2bf41a0804c809300e4024805115fa0136103804c80b704d40ad4051809200e40288057175a067c5e2405181da012601c861d000a0d045fa8bcf040e120c60c40398c3a001401c8341161a01245e7818d1731012630e80050682103c02987d7008a00dc1da804880731874002817300a2016c0308bbb176e00e42ce8b2508162efa030c00502e6014402d80610b3a0952030c61d03122e645ce803908162c8202dc35b081e03a45844033806612aa028c5a9000a12ac0198070809b2bc40288b08808705cc10380e8806f00142c4804d09a6138403b403380ea0b0c16282b90af2068c3b74005806618740024033806e081c0198005081e016c02181690093030460c4043808600dc10380330e262eda021c037040e00cc002840f00b6068c1198c18806f01f400280370c3a2fd201bc005081e016c119403380fa00cc1038037175a0014207805b0c4208cc5fa4037806601f41038005081e016c37084e509b61b740b48bf50c1207e45fb403380fa00cc57e80d500fa077c5f94033800a103c02d803700c200cc586816900e100ce05e804900ce02f406680430092304c0af86df0dc20ccc61285a50ace161c614843f000a000c36e80330c060ffc0f28b3f1732017404f404986660014207805b0dc21b7c0af858302d2159c2d28048819b0ccc37086df02be2f945f485830b4a159a05ec60d0009010e035803f0085018601b8333000a103c02d86e105861b7c15c815f18322f8401c858302d22cbc2b38bb707ae2e542d28c1b03fe07ac4b74037800600dc0308be1017e2cec06a80c9176e0f6459740618c320012021c3ab00f500de00286191611001603e80bd008617340f18037019a081c57e80050ff100de0f180bd008601f400186e10dbe134c36d84e102be093c5ea8bf3065a15bc2be82630fe201845a5846717f200dc22287af02ba09242b3415d8b1616742cf8bf717f62e2c2e0862d02ba1cc2131c07d178a01f40c68b8a849f02f4021820703c6093c3038c1a84ab06245ca424f87f202f20f1c0bd0c2e010a030c6df0db6161c12a806081db16a42bc404380fa010c5fa80ed17e60fd40efcbad03162e2a0d9c1a3175903b61fa8bad0b0603b457e817d83122e2a076cbad077e1f0c3098bf68087081c0218c1907ea2edc5ca8189019b035c584404380860fd406c8b0d018306445cc404381822e040c880d7008503060c581a301ae2bb205ec07d00b62fac1038bff017a030460140bd817a2f1c03e8beb040e06cc5ff40bd971e01f45f5820717fe033460480bd17b203b42a6817d0c0a301a0bec20717fe1b8436e861b0c06087c5d840ed840e2ffc2c8815d0ad60cb419980030dc2139436f82c509b6134c0af8a6b004e159c6058b4d0b4a18b401b8e87180d033603e8beb040e2ffc36f86db0b0e09540e7806183c6018205ec07d17d6081c5ff805b017a1b8436d86b0817b185c601407d804a02f40be8bff00fa2cac043835b09ca136c131407d804a016c07680bd02fa2ffc19c80c100fa300c06687fd049e073e5e381b3831e2e3a066c3db1812134c36d84e1169a119c2228a2f0ba62ae2060c169010d01f605e802502fa2ffc03e8b2b039e021e5d8818b171d01f605e8025180606cc076817d17fe15ac00182c30562020c01983db019a077c3d98755171e064458080c1167201f40434339971e06440c78338867f0694580433996023b045e3417d804a) (ReplayFast.packedGroup 6 0xebe0af876484b3003c00f816302be096412b865f01f90eb609686db05d63a521d3c88310ea18fc44242798d2a09e21d2c27f15b10e8e13f8a7e870f0b2c10d828b06390dde0d082630b3a0f0a1b7c52306ca03821b0c10f050619d417c87de86b712743d54343883e15021a0c1050e010cfe337836086731a6c34b81a0866f1474248848f07f2133c29f43358d1a193c162832c86670f34206433188c6165c22f432d8a4a1bf20fdc50f13660f5413b81fa85f7108431742e38a3e140438081051d5905c627b80f102e10b162fd85f5034109a627e8a0b0a7e135c2cb846284cb09a41328dc084cf34dc1338d24857f1b6c26982be858714a426542c18de2133426a87011d2a059215fc5e50bce075440542ad8fd23c3a153c65b11290a8e39d845107dd09de17482530bfe3a7c2ec81a0820b168c74f85c3020909c634783a684c7170c2d281a084c3144c153853284b714a41e785f50811011e02382fb06b2161437a401180220b8a12ac0110c5509460088260845b004411640f5802203d209dc0110275093e0088654849b004420c4249802217e211ec0110951071e00881c6834f00440d3423380221cda10ac0110f75081e008848c816300440584165802205920ffc01108d107f600883d283bf004415141db80221f2a0e1c0111df106f600883de820b004408241a18022159a011c011004505e6292868d0df901ae020806b07460dc4249811106a900fe01f8178832f000c0cb818b16c1066e0cb817f1729064e00182c3056207642a2807482fb15343504177885e12bc22f414785760ab412b40c78b76167c01585b68117059c0e140618022022c28c4039801a3c4200cc4230795004600c8061028e004429c8535018e00e20a3c1a100c103ce28f86fc81b30c241034091860a08742de407781220762030c06100ed01f6676807d0326065c0bf8dc880fb01f40c0819a818302bc1004075858601d205bc37f073231ba030c01900c214f4008409b9a86355c0c48c3a80fb36cc0c28df2809303c468540458a1e1964080813e808738d471283791c59008616c80f280330cd419880490dba006420780210086142c2ac85cd0379010e02480b70089008602480b7003220e40108727008501e606180bb0189011602288388033012400c852900fa20e40608045804201e200cc019008a01243008019009202dc0ff88390042125c04d872710aa21a427985130a65026e29483350666101404d80210fb23a24393817d10d20bf40a34019884602dc00c80491072008436e81ff0992131c29280d900f31c8439389168033006403c40b7809207fc29e851f066a0ccc2028019017614e401c80c30189020e04a8ea8809301242ad85610c06085405b855306660cd41988177015e1f4420283ed07d6148c28e80830126025441c85e703b61c5443789071112216416b81390ed23a24238815b019e2a0c46341db9072077c53e815a82ef0ccc19a80af080a147441c87270e2a246a024c55b0ac2180c10a8333066a012428e817680eb000c0ed4049809215842ad82330a3a20e420084cd0c0601d42b08553060a2dbc2f481ab043a07f2119c55b0ac2180c10a8335066605da10ac1ff0a7a01de03b883881b30cd41988337049a0ecc06c40b385ae02ca103c2df065502de19983350a5602dc20241ff83fe00440d0c1a1107107fe42280110e2a20e20fbc50b0bcd06860d0802183ee0c5410281f70a1207dc18a852d0042006409180ad029107de0fb872d105107e616c81a283ef206429480d30cde06d41848205106a2094238810f0ef21d14160883114fa1c8442041e38f9a1e6a0efc4f309da21420e7c38718e106f6003845883670c5410241a3852e0caa0d0c727107905f6393889c82e7059c10a8d5682e31e6c3b9844682d30c24102415d8a1a024c09f40d18a1e034409ac2eb027d03ce1488270817b0b6405e40ed8a1617ba074c65b05ca096a06cc50708cd033611482830cea2b52060c6db025a143c74840bd84560a4412d40ab84560a44043c30304ed004628e80110ac2156c1998335066210942028061015e180c0518159017e0f1404340a38a022dc2043c8dd0e46232203ec12d0a0600e203cc0db01a2031201bc19702fe3772008c03706e60064008807a806f0dcc2ad855306660cc401b85b700e101de38a884480eb1cb404340718d6a0e141cd83911c95014e29284e8809b0ddc1c18c74806f0dcc2ad855306660cc401b807c80930124357890e80931c54390891e806f012403c803706660dcc2ad855306ee0e3c64085b30d72013432c807500ed013619980490ab60dcc03c8377071e32042a985b30d7200dc02680710e2a1c8448f8053120901c6199833711fe243c24587090a4a244a026c49f1071012603c80370ac2154c199804d08d601c41bb849f00ee012405188e70bca243c2e88c8281470cc419b8ac4810f1c5446c407d8e8216dc648404d809a01c619883330e8232441b985530ab616da033c50b0de1013603c80370ac2154c1998331066e0ddc02680770092117c28385e500e2320a026c5530ab60dcc199807906ee0e3c64085b3190a00dc2b08331066e019c024845f099a141c02685e519061b944878715123d019e199807906ee154c2ad8373071e32042d9843f006e019c479407986620ccc1b9855b0aa631bc63983830b6e)) (q (ReplayFast.packedGroup 6 0x7c615283b083db0d9415641e7853e0b220d1c30b04f5066e086810082ef1c5c3948918826f178c0f04091859e13e409b403185b6024410e83050e8e0f7c3ab803082171c8c41f40fd8a3e03f4085819a81fb003c00f815f097603f40bb419b84b2003c00f816302be12ec364846e82ef1b0c35d825c82e310b40b8414385c2078209ac2eb005104ae106831c80bb04bc02e4127821e0d6a081c51b095e14fa077c1f103da36da04cc7230e52245202ec6dd062a3a52022c50f026900a6007801f0089007604c801d052e017401482a90606054c0f3409980520c24421856500520c24181855d0d4601741828099103a082c40d4099813219cc41d40999b8205ec40e4087810e02641338d30813309ac1328db2810f37ec1328d3680bf2454062890880bb00a41818822803b00a418283030aaa15940af801d00ba1b8c02f8669010e21dc451888d0416059c6b3408780520c141848087115e026444340878aaa159402e86e300be19a4014830906061574351801d060a057c04388711116226c0b386731b61021e2aa85650dc619a40bd8dbf1bd2082c339888280bf017401483090202021c0778029060a0c2402f88af01330264450405f80ba0404014830500be03bc080805d01320f12077c10100ba00a41818309013f231438588bc80bf1c2c44b405d80520c1c40b805d00bd02660af820b02f6059c6a0405f80520c24421405d80520174182881c80bb00a4181882300ba00a41768821107e206c53e882f02a6017a02ec15910761c4441b401d803a20fc014830910861c2c02e8101106d007631d805d07aa003c00e802905521bc42858099003e29f4081830506060c2418382ed1036027c45788c510da2284476885711f60b44114812b035213d404280f10ed22c6c0fa409f803e003c08188210db20b4404f886110c6217c42d884709ea08a40d487b0813f0b4436c812b013e213c44988b511c206a435b409f82560b4436c815f013e2234459884b035213d404280f10ed208e464f409f82560b4436c815f0452017c42488910f3603c40428769193e03bc650405f845204ac16886d9035207d43b4879b1029017631d802906120174002805f110e220c388887e80bf0174014830906060c14183805f1156246443388c103e6226a02fc63b000a0c24154805f0de2141c38888af0c8223ea02fc63b114e190450188f080bb18ec014830506060c2418382ed074e017402f84a1013e247448a88ad10d6230c44f86d9045204ac37387990e220d8413c81431205027e02f830906060c1418381270c7e027a093c19b0256068c36b805d0aca1574351863b05da005c00f88ab1232226c11486e70eee031413c8143024e2404087867708da34bc0f48d368287141415c82b7085e05dc28d813280bf159418483030aba1a8c14785d300be050c3848918851f247438789148347230431f88a28337219c31f885c828718fc4578673114501ee25c82fa8053056403d80290dba050c0628909032f1c1c4884143805201ec0ac86db0dba03ee48e89150e222432062c71d0e16246204fc707115d021e443870b10fd01ee014807b02021b6c36e8087123a1c54486408787a600a203dc0290562068c03d855d0aaa16d203dc0290063057c0188bb716ca06145c0403182be065c0cd8b76805b021c44285d110f500a60078161002e058c00e802905be0eb41638007018a17343798098805300b40148161002e058c1928030805b206c014802d02be01f42e680c900f60ee41df83ef010f174c2ea88ea80f7003c00b807a806300c4163402980520b640a18820805305840b1815f00520b1a02ec05d122a22b432088f680bb0f84452863d115500b6003802d1d2900be6a5818b1b4100b616e82d9001e005c0af832500fa2084016814f01ae02fc064807b06e60f041dc802f05020a3c0438822805f007c00780fb07b6057c0008ccf1aae33ac6a18ca91ad635c40f4805d005e110404f402d864a057c2b185550bce00b21f2c18d1a81050e19282dd02be053c1f28143051e22e404d428f851e20ea0a1c08702850f960af83db0136061c0cf8c3687c318fc32188f487bf05840b182db0e8e1a6416342799212229c31f890c810f005c00f8163060609e4043414382be208c0a1828105b6355c1edc16710350f660f38822876b19dc56a408782c6021a080c15902020ebe41f8723104d07960f28826862f13f425d853e820315742aa800f002e007c18b84bb096a12fc080835706e20ebc416882102aa14f440a80f100f60ed41ec8d0d071a34221ecc37b0702342a1dacc31185e0dd461943af862e12ec41743178a02109431743118ac6155403181c105d217a20f3c2591042050e1d783d9104e050c74a86dd0db60796421870d107d050e1ec882705de2054169812904520ed400f800f04b203ec00b81e510860c54189811d102e2074188882f00c620fc36b83171066043c23881430eee1ce40f38d26862f1494258431181e2090467d8ce5106609ac3468d0683cb0f64413881504520ed40f2881d06221c3441f8063105e091431d880302b5079637b83d903ca0c5c1ec88270e32054441b43d9902a0ed400f800f04b203ec1ec83050612207442183db107e29f441780f115590f6e3858159106d0f661d78e950db620fc1e9c6dd0e12210a1e2c70b114d0ed614082591041) (q (ReplayFast.packedGroup 6 0x34405d80c90032101a0fec3450852283c1f641fb8b0a1f0202fc0cb0866017a0b2c50702c907de2948176809714a40b2404785d6143c02380450096037c1ac858106b507ce36486f083cf109408141e58a3e26cc1ea857f0db6140c0968cab047e193c08f817f02ae13a4079843b0d760394068853e83bf0adc157811c83b70c4c08e41c7843e0c920dec68d1e1d0496172865b024900de23a80370e4a1cac38c8ad6806f11d40de8aa70e222aaa017c037005d06f6385871d1551069e20e87e08343175c00f419d850e0a0c4bf419b931609fc4d5419780de1f520bbc30905be142c0bb41818302319c0c18d70830306040c68c3e832b147420e845a82ff15fc2e2801e801f003c1d24177801e09e20b2c00f051d058e00782a482c3003c156415f801e098a0abc00f0589050e00783388277003c1bb4105801e041209bc00f04ed04d600781fa823f003c19a411d801e0b8a030c00f00c1004600780108217003c1284101801e139a07ac00f01e903f6007813a81f7003c12740c5801e0932058c00f0491027e007823c8137003c0e34099801e069a043c00f046501ee007821480ef003c103405f801e02c202ec00f05cd00f60078164806b003c0ff4031801e07f2016c00f03bd00a600781da8047003c0de401f801e068200ec00f0045005e15586eb0c71003e00e8319002e003c2ae855502c2057c00f85b500fa0a8414f805d05ca00d416a401f802e007418c800f00ba00b41d6802905d60f54340801f0532032404d4029803a017400b819b063200f4056815a803f196c014401d904e005c36d800f0aba15540b0815f003a0b6c1328303063e01f42da807707b1005e00783af003a0b6c3a385cd000e058c09a800f075e007416d87470b9a001c0b18017003e05fc01882110329007e00b800f075e007416d87470b9a001c0b182ff04220e9a00bc00f075e007416d855d0aaa057c04c807d002e055c12c85b4802f026400783af00f6005c064809b003a0b6c1958307003e0c0c08e815f00fa1d1c2e6800702c6017c04f808705021ae43ff8820813f027c4614099801e0ebc03d815f1562003c1d7801d05b61d1c2e6800702c615742aa85b502fe04d202fc05f01f500b6187802c80f7003c0b0815f0eb6007202ec31902ee01ec0cd81e4807b005c00f83c502b500b634f868f0a12047a012c2cb0471003e2b18555004a003c2f285e704460efc0f2809906c6055407e400f807a1b6c06d80c3005a003c02e80c507ea01ea062c321064e3a5203dc1f30286234202ec6990049003e01e8025005a030c36d85cd0aaa003c00f85650a5201741ab836f0876001c099405d8a52030c06d802d1e161b6c01285cd007a157400b834506e2001c088402d804a00f42b18555001e17a41aa83590622088c03d810111a21c9c469402580ba033c012834309aa142c1df8135064e058a012c05d007a15540078359004a141c016402580ba0094016c02d077d00965b7802480bb00f42aa800f084a3bf4067854107ee0d5201ec05d007a21940128321064e03145b74025819e04dc06d8025021504de0b0815f0419042e4d9810b119621e41e983db0fb9042e09b810b1d4e07cc0a1c717122104de39688e48217158c2ae85550aca1cb444b885301661662080c72d0e522422012c0d50aba15542b2815f02a2066c28080250dda0b94335807b0b660a84164403d80ba05840af80cf10ca00b40f28099077e3a9c0aa810b02020f840a183de805b0c9c1118159005a04d401e8162826b065c48887091219017606d85cd0ac615540fb822303a6075406a81370bca01740cd819d026a05da0cec25d026b001c1d881e680bb07dc2aa85630446075409b85e501aa0afc0e9821f0b9a057c02e888f11a20f6c0f98727000e000446983b1062222c4466817b189637340ce81991bae371436586c71baa10fc6ed405d8e5a15542b185e50b9a001c38b87291d2a2444484830f00ba0c4445e88f11eb61bc42f7863b114e0e8c09a8852826f3aa409b83bf877e2344391890c83ef033c2b185550bd2158c2aa81f710150fde03d835887eb142c1e6851d06c6066c20284e9073e11ec22484c487e7107c049868a87c3042c46543df909a21e4059888e87b7234420a88ca83cf15742aa815f0b6a079a1e9c879109a021446543c5913204f21dfc7210e5a23521d8c6dd061e3a5204cc09911aa1c6c46943ad850a208a0cbc7210e2a2472062c4d309aa3a5202fc05f018a065a1d3c89f11421c2c38388971136055c12cc259020105fe14b81008137057c04d817f11710e9616f824c84ab05ac12a43618862032a1adc2eb0ee9048e006800902450d0638589ac864b0c2c773417f841205fa07ec0fd0201049e17c8126809b0e1402640518722014202bc38b00ad04de1748136820713f4081407b89fa01ea17fc2db0ebd0ac6285878c807f15f401f4075856201d2176c00316c90b9e36d867c836f0bfc0db42dd83a21cd2123c003048d0b4617487a0840f0c3c10342b9879a107c22642ad8a4a0ce438042a58a4a0a3e16f830904f30d04766426b8cde22fa0b1c16102c61b7418482c680ef0b9c03b42678d761bf20cac89f0e1222820bfc15f013605fc0ca8c4884cb0f7c00e425d91ae1c3c469423985e6153c238421d8cde0e9209bc16102be04da106c2e903c107ce396871511ad) (ReplayFast.packedGroup 6 0x144c00d8715054a0d043968415135e0c14110815305be29f454181f9065624e44e8899f131e09f417c822905a61e6c07881e3033a1da43b689bb0c763a243ca84b70de2051412184cf099a041c0b3848f0332259a0d7c72d060501b64cd82291315006e0d7801b02d201b40b7c72712ed00de01b816e835f01b438a897a80db006c03684eb09de13c40d7816902c60a720d7c06d09da13bc00d81af03d629f44de41eb80da13bc0f58711138d07ae27789c2835f0cc4036416582ce263a036c01b00da05940b487271385059603680758e2a271a036c01b053601b40b481630a1e01d40b28727029e27a20b2c07500da006c14d81690e4e02cc0b2803703d505960b4816f03d501d600d806d0536058c287816900ea01fe393893480eb006c0368169053601d4207841100fe0d1203ac51302c6143c292816502d20a4c01b81fd0a661f6c3b583e70e4e258a01bc52506121c0434d869702c61354111803704a206bc03a42938a26058c287852502ca05a40b781ed03fa14cc3ed876b0f360f9c4a9416f86121a7c0b482df0446291a036c715003601b40b742478bde133426782970e7a196c53e82df04460b540fc869105661b3c17385a1092905be0a7894e80db006c14d83410e2a01b4340841512721a04289814114fa091c0b78532848f1cf424b824701661a4416a896680db0d0414d871500360a4c17e851314fa27444c7841503c61e6c4dd8769084612dc744833d00d90a763938ac08537006c1928322838b0f9c04281c48527054c49c41eb829e2832077c44b14fa16fa06cc0d901de337c0f58cdc848f196c14b86d0842b193c00f41e992e225a40788924833f26ec25189d082df148c3ed876b0fb23a244a789d11272144c17e83e70f3605144b3898f020e1cf42f782d5099e0dac348849481b338546ec81e919c101fe0b1819f02de029c05480c30a4a3b340b4869f0612085403f816309aa0b7c06c80bf01760a7436d83ad048e08b479b8748842b088c3a9829d01b107f60f684a5126a02cc4b141ed925e02cc4ae41bd8a0a07f20afc55f02bd0606310833282df08545a1405f825e017a09dc4b70379047e36f836082370c442e4411586323b12046c5c30275021e28e835c80db191419385a303d901162918365096e29cc34681bd08863dec0f684370dfe01b42fa82bf05f6029c00e401b8e5a006c022805d8e4226b2022c02d0f8a0f544d9857f0e4e047c4d540378ea6050a00dc01b0a5e011401b838f00360c1c022c1b30621006e396896d0036052c1d3835b076202cc1d7401b803600b638a89ae803702b408d814b0a4e04bc0d9831505fe0b441498045027a1d4c2688481091200b40cd829b003610146e3816f01ae060200dc2e9092e006c0438507022a1a6c02e4045862a023404480bb00890ec638a89fc875f1c5451543ad85ca198c37743a783660e9639389aa871f1c6439281b313c90dde3938a9486b71c5454b432f8e7a197400f415f9e0a057a193c365065e0d942918645033e1fa4193418b99fe343c0c58cfc86ab3a9c15243458e4e26da1a1c5c30b3a180a0c2c0010b56061203ac07505b6137419541859b6e0614708421586120852040c08104aa07821a0c7270ccd0c8e393872113c1045636d85070645014e36e8052805b028408a804507a200b20cfc3650fa100be0178d5f1b72061470c419d933e263c53f89d083331a1c0cc4187833a1a4c0cf81868673383c6ff839118b5066634886bd0671060e000819918ca060c6e2419983321aca19cc2510ddd02962a680a4866b3bfc1998e710c1e39da199c60b0c3639ca198c4f109de2712196c80f1015061e0c38c4a864f171c301432582d20a92106c20d0da50c86390894c83c713cc25181e2863f0e6c1c78c7086231cb418843198e5a0c1a188c7270e422a9a183c3410e422aaa181c7150e4e2aa217fc78505261a5c0ab42e78cb60b9c07442fb878601041e442e7916e3b4a171cf131da50b561288274836f0d442c281b68313321c6ea81891c1d05260a1832c80bb052402e42c59a02111470040878a0e10bc291848f09160cc41b586610ca6008c0ab8086851b04c443941cf879a100c1868156833b31946e281891bdd066e0ce819b132106760cd899b051a25f20cdc19d0335070e2f085db003d06ee1f681bb07e1042e1b6810a823332cc02b81cf1c8d00b608c802d0386020215fc5af0b62007a156c1af03c10a9638a872113c90a8639389d4850f012c143428f8e2a2762143c7270e2a2b32141c5ff0079092618a852d049109e62878238813f1a1404f40e781ce1faa13bc7271535099627984ef140109462ef85d9003d032e396825080bf1b7429680cb08660d8418a805e839b07240e682c681cb03943e9426386d2007211ec23d06ad097627f8427097e2dc212cc4bf05f5094638a8a9e849f1c844eb424d8bfe02662948098849317fc04c423d801a10ea04cc7010d0a026211cc23f026d08ce2948164842b17d40b0420d8d221a1c00f42078a5602b40ffc41f1e6107be1e6848482ff10d42dc41498b8a3a7a068c229050607ba043c3cf0bb21f1a02fc34d069e055c02f8087066612f2023c3690fd10116293802d029100661758179018a170c09a40158a52143c36d812d01fa0f544d9823f008e193c32b817f02ae047c27486fd08761ae400a80e5008a)))) (q (q (ReplayFast.packedGroup 6 0x644e080150042009c4ba830504420812013c14f1292002c3408933016625840e48247048626644e989df08e217cc0a34021802a053c00c8045002a27044a480271266276c01082e70f0d00864b087870446012c283800b004200dc4e589990053049c4e9402782a6005600c8045002a009c01489a9049217da014c9a902b609e42fb4015803226a44e08961002a052c49982e70bed005602280191352009c0ad89b3006604d42e185f705d6018c1ea852904ce0052013c0191352009639489da803305640228027005200644ab804913450066014802512b625bc028810d13061c5c4e38271132609fc09587a70f523a243b58019125a1e6c4de84bb084a028a00cc271132605344d989450066006423889be80a301b4012c02900a20434012895112a6084c17882cb010e248c038827112aa09fc18e87a90ed602443cd80eb03da018c32c81c10976119438185750145021e0f280718e2e259a012c051005205540388271043204340a88425014612d425d8025016624f44b8896912d609044b94025924e24a44908025126101c60aa80290e2e25ec059893880a30144394896280ab0da40394051805205540bc872901e500a601489a312ae17542808051021a25fc0aa892b0a3a096421289a10a7e104c1ee84bb134900a601487171d4e271a014c15500a204340a887170052086449d895312ce09c402a831312aa257c10e87e480531c5c0a8810d005224ec4a9896704e201544aa802512bd00a60a8810d0baa0b340388029124209c40e2894103e101c61668717021a0bcc038831d010e09c402a808d0eee1dac1f3892704fe24a2046c2f3070e0c0a043c717070e263a038c6a70f4e1ea4744876b07ce24e413882fe80a33a9c06f4027808a01c408688050cb2009c31d89bd1346260c043892d04f20142043c3a3132609c40284071804e268c036c7291385014638b89c68087393c73583911911009e0aa80268053250c38b894e804f04740228029004d00fe38b89d0804f140417480631d3e1bc42bf802704b20d42013c03f0a0204dc1748e9f0de2009c0e880c301aa036c02184bf0cfd010e0388413000216b4028878f1911009e01f8501084a0964280813705d23a7c37880710826009c05f804300a30d0c362808680871404174813700e2018c08680ff1d3e147429f81f30086057c06c81e90315010e07f806d0086189418d8d0f009b24ac4d280f112fd009e01381f3030d00fe0a8850104a604dc1748063021a3a7c378857f0356087c3b18425009a01c42098051017e03240e381d91d8200fc10081050b4a1b4c02184b5024201b4312831b1cea398c69c8473134d01b60368e0906f23842028c0270d8a04642d280c0804f0ce430980270b3a16840c480511ca5009e19c86250c26009c2d28e7280e33cf44d0404d8afe12fc33f808d017e0802013c0270df601c4312804d1901047601480df81be26ac38789ae81bf1c5c068c72913c501b66ff86110c46381c2ce8e02805301140f3815505d2140474f81d103aa1bc408e82b305a2076c01480d501b6028c11c863b053e05e406f8257033603444d5893500da262c101824508aa273206fc29f01be080c4c889ab0512060a101c72913360a140c1c17b030632dc1eb8dc283cf0114280823905d2076c01481e681a31ca44c88943125603444bf41e782f20a7c10881e71356173c4cd41e784221ca4382899082f325b4394897681a3034406689a503ce269a022c17913ba270402287090e36277c4ed82e312c2080c173c0b31d4e25d2171c309044608160fc800a8407054c499417982b20112081c17b12a903ce0598934808b0b9c76182ef0e460bec39189a3008a255c753804992da02cc0aa892a808b1c8c38d89ab04e226440a08155040625b42128045134e04840878211084a1c8c38d89ab04e2268c2e8896d1322268c0bd8d251a5234b406184130c46096c4d08d2b0b621792022c92b04e2268c0bc820501e6040c02285f505523c4c4d28ed313420d4c1718413067601244bf42ef9d860bbc0a8894c85df0b9c76189c505de25940aa8ea7126e02cc4bc42ef935a0b9c761872913c20bbc109820312f10bbe0aa8937059e2714138899d05de080c2128311082626e40228306862310944bc8155126e0b3c0a08271133a2714188810301e601144e78f1313720d4c19d817b1b990c464ce82ef060f275c2388e890f4e0a1418e42e3847e09c4081817901e612d434682050e7a0cbc17182b302ae1b342be825e860725f4238898685ff24a449a847100aa24c2079c4b50d1a0cdc34680f285f705444a142e785aa26bc16dc72313c90b56384871713590b063968a90853b141c332859a85370bac4d983d500c615fc3278529002a055c133412b859a0bc409542938e422a72121c309044607e20e4c2db0446290a0a3c77b1026145201cc2d9024200e411582910ff504f60e48146820f0b8436e865b04ea17fc2ec82c08117030c09e4075842e022a00dc01b020e01d44d182430e3201544e342438e5a0dda03ac107048605a403a42438036041c38a87271d4e2b0a083c10704860a4c016c72d00590a4e39683a68487053c08341fd9d4e0d02083c10703fa1cb44a141fd820e078c0b481eb8e4e252a0f1c715129d067615282050645041e00d8ea7020d0666393899a828b16042c28790820f) (q (ReplayFast.packedGroup 6 0x4c076812b0646053c03f81eb0332033412082331399004e01880f312fa03cc076811714fa017c17b80310026261408784990249045e07980310e422632079c0ed025604d4079896b022e29f4492893d048225c208bc72112f103ce09a80ed025604e453e80f3125213cc288899509321e6c0b8876b0c761f6c4f885330a1610544c940f3806203fc0a38117128e03cc108817b01e2088c67c40f384520a0409780f3128d051e08b8920827304d409c8721022e253209cc721133904d60a780ed805a04dc095805d0e5a24ac4b6808701fa03b208bc281022d04c649a81711399006649a8963003225da01bc241006e274200cc167041606a400c412f8026059c49d411785fa045a095c153005a04ac14d81368257054c02e40138062004c49f411d846e07d2075c2e90a0e03aa049c41f012503ce169851680330b5c00c40ef80ba3b0a072c49701c9000e00181cc81671414059408d815204d2018c23500610226044808c81030aec04040e98a52073a073c2df001e236c37985d70b5e039a070c41f01e500a6157811f02ae0d342ee802881970a2c0b940b3826210cc0a14091889204ca028c9d500a2276201cc23500620d5401c823500620244753802c81230b9414b8305142101f603e80c904dd01f6137807d01ae0a8a03dc3811ccd01b629580e08067035c064881f011e035c01940598ce201b44f14039846a07f4018403380820fb2018c09100be004c09c803100f60a9401c807b054a29f407780cb04ea196c14b803305661e240748059016503be38a8068816701ec15281e301961a0407780a1021e11ac09082fd04c205ec3148d2481431c544cf40338bde09d40fc80db0186088c0198f090f0100c6009805f0272024403d8031036a0c240fc832102a6036c11180cf01421c8449b896501662d0c08e89c4814311ac050872105fa273c097899c80f70d0416c832303d61eb40a982fd00f611ac125852f098607ac0908727133604ac08782610c4618743088d3b1a7a1d5c69f4039839200e2018c30903f203542c982970bde09d4266809b0061028639085f080f701ec05040f38a0a0f3405480a700c203cc00e41438dba14a426c413980ba004c297815b0a1e17bc09bc72d074903e64a18723129903b64d180b312ad034e06780f88123024409b80d30e2a276412182a081a7017c048813701a6257c05981531261034e048813701da1c8455d82d90a5e1c84393871515962b3c20f8b43052e0c24161852902ae0cac069865d0056030c06a80cf0daa3c2c04d811d09820e7c43240ed937e03b42858286826f024400d80cb0a46006c18481770339032e15280ed0681024e28683f301260cb2048c05f01221cb409b80cb05261a0407689f9058202cc0438a26826f006c076805d8e5a0172048c0910e5a09da048c52f023606bc048801a816b02540ee40538a461b6c2858053016904d6291841f193504be087812584d61e4a02fc969002605bc097893d0e421c544bc897b0bde29f40b48125099a25c402f897312d6034c21682f9021e0cfa097c72d12d9004e3968013029e25b2009c14f00261cb44bf412d8e4e262a088c715131d041e03e845d04dd039e25b820c8027039c396814f074a053c009810700b9004e0a7801300b9016e36e812f0222016a091c5730385039e0a7802c80d312644e8405f92e212644b9401385ca0c5436e812f0cb606cc28486ef0f0a089c25385c30bd2012c02f85830026048c0d8822d00d208943c1405b862a1b74282805b01cd04ae27984ed140d041e18a8106824f0bcc01041138a52200408d400b8016044a08ec3cd0a0a3adc781880a822f08a40bd8471021e220203ac0750bd604e2089c0251d8502b607280ac81c7038c089818f034a3142089cde3031a325a072c0e5063e010a072c389072a0e5c63a40e39c7e31ac0c88dca817b3224180838318f902b63fb8c868157038c77840a1852208ac05e88b71da602aa012c0250372005202fc0ad014100a61e6850b083e0faa012c029029e009202dc315015a028402f81170226018201cc2970456016a014c029007200544ef850b0e1e17bc4ed405b85be0a9a01cc00b004900a64a4805b004a00e43d680151332272c28585ef02c600a44ed403980b608ac012829102a61a7c14e803909f5009601289a880b70394005805a81cb002c01280150a161b6c4fd812d05d6024c0ae8529079a107c0dd83ed09d207bc0724023883e008a082c0ad0a56107c798815f1e1503ce1a783ec816b0f3405a40e78a5604bc1e680ad0142107c27480e70fd1017e20f805f101502d61468523083e0ae4785815f06da03ca048c5250a161b6c1e6841f00a60a3405480610a820c342eb80910291014e292850b0db60f3420f8f311e160a3412d836d00c20c340ab8143086a02d40294023856214a42858f3104b617ec082815700460af408f40d98a5202bc06c40f380c21502075c6f11d3e15fc03b4025802a17dc07e802481b318040ff40c19eea09ea010c2cf0041026e2c18577059102462fa809b02ae050c0bf408d835a2602043c5ff05d208fc12682390566021c2e582150ddd021e26785d904a21ba4141863880db19dc4cd40518ce6265a025c213041e255a024c6f701bd0116142828b12f900de11483b4804f1c1c4d740218f360a2c2274019810a06fc1f34015808a) (ReplayFast.packedGroup 6 0x3504032808a804f009c02ec00f0f05009e06b800f1ac20004043807b1ab2347c6ad400f8126356c0138c390782002c02e800100ea356400784af017e00ea02ec53d0015009e04b80931ab6020400083bb00ee356401386c50211009e04b80810002024c6ad83bb00ee356400a83e3004a009c02e4097812e02060498d5b0102002c25f80990aee18746b140999dba18446b240938752024c61c85bb0d960f946ab40978a7a0002049c00b0fe62d8c176847700320052046c1590015016625d84bf101d014602c805081170dcc1af402d872600b2044c38d0059021e1c5802c81030e04016407b86fe00b203bc37b005901d61ba802c80d70e64016404180060102019c03300d5003e2bd800e80db0434012406992a225a4065896c8047008c005405780060892023c069066a01b419a860d0c323882021c159004900a601483cb005900ae01684c50051002e01280ef004a017438d8043008e0c24015800a808f0094043402b8a521c0404c829703f200ac06d80d50136011a00dc3c9003600b201cc3c700ae00b601689a102b200e2016c0391e7a00b40ef8501002a10ac05180fd0026050c2628477086a10dc046806101d100b639189b8804f358c3728d66803702cc013801b005a31fa039c55102f901b670e86091c3d006627f83cd0031016e18580c080231b6c00840558bba0682001c0030029013e28e8316808f038c30b861d1912375c0c68e34806f00dc4d6871b135500de394872313c100b6013837f1921009e059801b072a0df4640401b87320e5c03d40118dba006a001c00309fe055406d80d50186033c10f8223034e0e7428e8ea9005a0c340af8f67039607440e985db02ae00443a6811e8023057c0ab8f67079a147427f8011056e026429f8161003f0e7c26240118b4a00cc27f8133020218c421a863708720b1c778830f04be14fc14c839f0d9e1312001c223004a004400f8037002a088c1fe800b05c2030c0368367008e0c5400181cb0245000e11183fd006e0054061806d06d202240058047062a000c04582070296009c1e682e1019e219404081e106920d1c055813d01f6055c12f8651053d011e1118025022900de013801500160b8406d80c3019e087c11180b505ba056c29582071e16169401b8105055a180a01bc0150446002c01380b502b6036c061852b1e160c5404582730fdd009e00a800b043e088c069823b02b6016c082401f80ea1c8c01b40118112002c170802501b6035406180cf044605040ad80d3022a046c0568055002205ac07b813f009e1e040db834b0e66027c04c4011847e096c0a08027008e007c0b6865d00220da43f480730276048200fc359007a007c1e386510462098a023c25b0b620afc01e8651045e08c431c80470039009e29481b7004e024c03b80c70b6e1c042be809e8127015c01487970216130202ac09701260dbc0ae812100aa03d205ac097012502ce05e830107360e14731409f8552191a02bc09f0232015c05b40ad82260452052c47b04d9028636880c70da9000e12a8002813f046404f838d06ea320204fcc750702392a011c0230029021e02e870900bd02161e6841d0a3a069c0af840880ff1534344407d86c6005203bc0a51e2901a60c083350c2a189c73e4027804e1c8c0344041812a0fbc25680b4801f0ee402083568017003c0054025801e009203ac00f142501a60078a8a80bf003c4ef405d801e2772021c00f13b500e600789b4806f003c50b4027801e2ad2011c4b506c5006e0138023003500ce36f86e1003d00560078014806305ec0878d24805f00bc18987e4805f027c64e402d812a075a014c0ad01ca00a4021838d1cad00a61cc8750804f009c39187091551009e56b8717154d008e38f802680371c3c3948aaa8033147427440138a52107c059801301c200a4798401381660384011400f801e0d0400c802d0026058c285801a805b003c1914013801e004c150400f806200b400c8037003600bc02e803900be0b7c53e800f0372142c0738aa30de61bc403480330d8a041a017c0190062006c01b802d052e017c16f8a7d0372142c55186f103e61b1c0178329003100de0168019006e29f4018801b00ea039c03482df00ba142c37882350372236c0ba86f3001e00cc362807c80671a4436985a10a423dec0194075806e006416f80310036142c37886c90d8e017411a81b911b605d453e802f8062006c016802f0a62061421480698e2a067a02ec019006e00c400d82210186014a01bc02d054900c60168013051d00b601680fd002600640b4824e805b00640b48013049e054c13289bf126200e44c3802d010e257a016c2d3010a175403a4019826e00b400c805d01fa006a00cc72d134e004e00c83410032004c0188221060a07e438a898f002600c40a78221060a006409580690e2a24e415282df15060cac13e80a1006e253a034ca7d054900c601680199d4e004e0098341002600c4088812b006203b400c8a7d01fe0b7c009871500d203cc14a8a83029e088c551893905a604a44bd89d1129e259c07881710f36059c17e81a90ed233ac5a2811c80bf1c8438a8a7080330a94009c03100be04b409580ed0026017c03f846b0e4e00c4297897704220064111807701d6051412580ff09862734162813080331c9c00c81f7138501fe191805f836a004e0188013025a))) (q (ReplayFast.packedGroup 5 0x9c1f48029085605640a885cd000e0f3427f80850dba008c404802b002600da016c00b002a009c1f480290b9a001c21584ff097e0234016803907fe0d9c1b48061006202140a1843900aa00da018c00b002a009c1f48029011a12fc06c80de805b0eac0164029801610ac0648028804f002c03e8027002a002c21584ff079a02bc1ce8eef075200ea013c00b002a10ac27f80310b3a009c01a8017097e12ec37b83430e5e075c047864c806b002c00a85bb0f4a0ea475480bb034d00c6005801506c600c400a800b032a0e740cb84b50b7500c600a800b032a0e741d080bb1d5100be048880e805b002c27f86ab0172069a012c025005a323c0438c98805b00b40448e74804b397463d806b1ca9007e005851d00e618cc05887e70d41000e046801f0092000a00fc001002e023416a40038016005421580090a3e033c0618017004e000c75380311e163aa40298013003d005e00480170016008e7538021802a09c40118159004a03f407c8021009600ba018c42b09fe033c06181d7061a096c2f3402f8242015c0178723134e00c44c8402f933a00c44eb4021804225b2012c51f002a10ac18b825d0006025402085db0bc200f43f282a9056a0764256808280431c8c4bc401782a2002a004c009135e0b6c00489af00020342007c363079a147421586db09fe075c3978e9f0dda023c05d82af076607ec785400982b2017a002c2a91ee10006046806d002a009400088db000a015c4bf802f00b900060468015004a00040078043000a009400a800102aa015c215806d001e0a6401088db0a161b6c356806700ca0aac1578035007e12fc02280170462137c06780c31d42016400480a5034d01160128015000a015c215815500da0a6401086db034611e400c403f802a0d8c012402191b601b40e080630976196413485d7055600d40d14001802a00940dc8155085601b428586f912ae059c000804f009a03fc30e86110c4633d467b8cf304b21d2a007c025002a236c0028057005e05441048155019e003c25d8659037a0282007c03f001e008409382f5129d003e38b8938800b009400a806d0372236c0ba800f000a01d414c8271008a017638b898e808b00540dc805d00e100160078015000a010e3648362801f010c00a88db00da06e40ba8075043601dc0078271005e01140348db302f6040c0b3897c80ef005446d806d037205d410d800f0e2e05944b3407592ae25fc02ec21700b901962eb86ac80bb059c007403b9ece1d2c397400f801e009e03e800a801f009c00783bd00b9003e0078783001e358401383ab1ab6163c00584b300760edc6ac80010172329c04e87af1db6) (q (ReplayFast.packedGroup 3 0x540ac800f05aa005c01b40058016009c00a842b09fe000c2e68007000a0c34355801301ba023405380a907fe006c0108349097e00740248009028610e40744021801600542158003000a173400384ff061a1aac009802701ba0ffc00d87e3011a054428e801f069e008425a8011003210d40ab80de8043002c2e68007002a1314010855f047a006400081931465007e0058059002200ba009c00b002602fc0d340138b4a00ca002c0c9001600b400a802707d200a400185cd000e10ac01c83ff0b4a1e5c0ac801301b2002400f8005018a0b5200fc00b002a0f3427f80110032202400f802500b60142009c00b002a) (ReplayFast.packedGroup 2 0xb002a13fc0028195073a02ec3558001073e0d8a000c00b002a13fc002839d004e10ac00180bb0d5606540378079011a011c1b1800b002a0f3428e84ff003e000425a801108f500060058015069e0034001837104da131400c8001032601fa002c00b000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21948 : (runProg 6 (evenMask 217) (s21948,get4 s21948 0) p21948).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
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
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6179 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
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
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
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
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h56 h64 h72 h76 h80 h83 h84 h103 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s21948 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3857,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1197 u83 83),Z5159,(R Z1197 u83 83),(R Z1197 u83 83)⟩,⟨(R u103 Z2023 103),Z6610,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u103 Z2833 103),Z7645,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z244,Z4352,Z244,Z244⟩,⟨(R u20 Z1415 20),Z5700,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2225,Z6850,Z2225,Z2225⟩,⟨Z3024,Z7844,Z3024,Z3024⟩⟩,⟨⟨(R Z509 u76 76),Z4682,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1569 29),Z6000,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2358 109),Z7231,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u20 Z991 20),(R (R Z4981 u12 12) u76 76),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1825,(R Z6404 u83 83),Z1825,Z1825⟩,⟨(R u113 Z2554 113),Z7526,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4070 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u72 Z1235 72),Z5454,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u103 Z2061 103),Z6668,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u56 Z2856 56),Z7678,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4418,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R (R Z1465 u76 76) u84 84),Z5744,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨Z2248,Z6905,Z2248,Z2248⟩,Z3046⟩,⟨⟨(R Z561 u76 76),(R (R Z4904 u12 12) u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u80 Z1640 80),(R Z6052 u83 83),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u109 Z2412 109),Z7313,(R u109 Z2412 109),(R u109 Z2412 109)⟩,(R u64 (R u56 Z3278 56) 64)⟩,⟨⟨(R u20 Z1007 20),(R (R Z5002 u12 12) u76 76),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1847,(R Z6442 u83 83),Z1847,Z1847⟩,⟨(R u113 Z2604 113),Z7546,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4116 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1327,Z5516,Z1327,Z1327⟩,⟨Z2151,Z6800,Z2151,Z2151⟩,⟨Z2962,Z7724,Z2962,Z2962⟩⟩,⟨⟨(R u72 Z385 72),Z4502,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u93 Z1496 93),Z5814,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2290 u76 76),Z6993,(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3087⟩,⟨⟨Z724,(R (R Z4925 u12 12) u76 76),Z724,Z724⟩,⟨Z1736,Z6154,Z1736,Z1736⟩,⟨(R u49 Z2490 49),(R Z7489 u83 83),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3327⟩,⟨⟨Z1117,(R (R Z5024 u12 12) u76 76),Z1117,Z1117⟩,⟨Z1864,Z6482,Z1864,Z1864⟩,⟨(R u49 Z2682 49),(R Z7576 u83 83),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4218,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1359,Z5618,Z1359,Z1359⟩,⟨Z2184,Z6826,Z2184,Z2184⟩,⟨Z2989,Z7769,Z2989,Z2989⟩⟩,⟨⟨(R u1 Z408 1),Z4594,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1531 93),Z5962,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2323 109),Z7148,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4961 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1789,(R Z6352 u83 83),Z1789,Z1789⟩,⟨(R u113 Z2516 113),Z7506,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3420⟩,⟨⟨Z1146,(R (R Z5054 u12 12) u76 76),Z1146,Z1146⟩,⟨Z1956,Z6548,Z1956,Z1956⟩,⟨Z2779,(R Z7615 u83 83),Z2779,Z2779⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3873,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1201,Z5184,Z1201,Z1201⟩,⟨(R u103 Z2027 103),Z6620,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u56 Z2843 56),Z7652,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u72 Z276 72),Z4368,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u20 Z1422 20),Z5710,(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨Z2235,Z6857,Z2235,Z2235⟩,Z3029⟩,⟨⟨Z524,Z4698,Z524,Z524⟩,⟨(R u93 Z1583 93),Z6008,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2362 109),Z7248,(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R u64 (R u56 Z3266 56) 64)⟩,⟨⟨(R u20 Z995 20),(R (R Z4986 u12 12) u76 76),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1829,(R Z6414 u83 83),Z1829,Z1829⟩,⟨(R u113 Z2558 113),Z7531,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4080 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1255 29),Z5459,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u72 Z2069 72),Z6680,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u64 (R u56 Z2860 56) 64),Z7692,(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4452,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u93 Z1484 93),Z5751,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2266 u12 12),Z6948,(R Z2266 u12 12),(R Z2266 u12 12)⟩,(R u64 Z3053 64)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4909 u12 12) u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u80 Z1649 80),Z6070,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z7324 u83 83),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,(R u64 (R u56 Z3282 56) 64)⟩,⟨⟨(R u29 Z1044 29),(R (R Z5007 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1852,Z6456,Z1852,Z1852⟩,⟨Z2628,Z7553,Z2628,Z2628⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4134,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1336,Z5572,Z1336,Z1336⟩,⟨Z2164,(R Z6807 u83 83),Z2164,Z2164⟩,⟨Z2969,Z7734,Z2969,Z2969⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4516,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1500,Z5845,Z1500,Z1500⟩,⟨(R Z2294 u76 76),Z7054,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3094⟩,⟨⟨Z776,(R (R Z4932 u12 12) u76 76),Z776,Z776⟩,⟨Z1751,Z6186,Z1751,Z1751⟩,⟨(R u49 Z2498 49),(R Z7493 u83 83),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3351⟩,⟨⟨Z1122,(R (R Z5036 u12 12) u76 76),Z1122,Z1122⟩,⟨Z1869,Z6510,Z1869,Z1869⟩,⟨(R u113 Z2720 113),(R Z7582 u83 83),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4244,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1370,Z5636,Z1370,Z1370⟩,⟨Z2188,Z6833,Z2188,Z2188⟩,⟨Z2994,Z7789,Z2994,Z2994⟩⟩,⟨⟨Z455,Z4612,Z455,Z455⟩,⟨(R u93 Z1535 93),Z5974,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2328 109),Z7203,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3201⟩,⟨⟨(R u20 Z895 20),(R (R Z4966 u12 12) u76 76),(R u20 Z895 20),(R u20 Z895 20)⟩,⟨(R u103 Z1798 103),Z6362,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2522,Z7510,Z2522,Z2522⟩,Z3451⟩,⟨⟨Z1154,Z5070,Z1154,Z1154⟩,⟨Z1969,Z6556,Z1969,Z1969⟩,⟨(R Z2783 u120 120),(R Z7630 u83 83),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u56 (R u20 Z1208 20) 56),Z5252,(R u56 (R u20 Z1208 20) 56),(R u56 (R u20 Z1208 20) 56)⟩,⟨Z2041,Z6634,Z2041,Z2041⟩,⟨(R u64 (R u56 Z2848 56) 64),Z7661,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R u72 Z287 72),Z4386,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1440,Z5719,Z1440,Z1440⟩,⟨Z2239,Z6863,Z2239,Z2239⟩,Z3033⟩,⟨⟨(R Z536 u12 12),Z4706,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1593 93),Z6016,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2383 45),Z7272,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u64 Z3270 64)⟩,⟨⟨(R u20 Z999 20),(R (R Z4991 u12 12) u76 76),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1833,(R Z6422 u83 83),Z1833,Z1833⟩,⟨(R u49 Z2579 49),Z7536,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4096 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1299 93),Z5476,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2115 109),Z6755,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2927 113),Z7702,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u103 Z341 103),Z4470,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1488 93),Z5768,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2271,Z6952,Z2271,Z2271⟩,Z3062⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4915 u12 12) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6082,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u64 Z2452 64),Z7332,(R u64 Z2452 64),(R u64 Z2452 64)⟩,Z3318⟩,⟨⟨Z1091,(R (R Z5014 u12 12) u76 76),Z1091,Z1091⟩,⟨Z1856,Z6464,Z1856,Z1856⟩,⟨Z2668,Z7564,Z2668,Z2668⟩,Z3633⟩⟩,⟨⟨⟨Z88,Z4164,Z88,Z88⟩,⟨Z1348,Z5591,Z1348,Z1348⟩,⟨Z2174,(R Z6813 u83 83),Z2174,Z2174⟩,⟨Z2976,Z7743,Z2976,Z2976⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4534,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u29 Z1505 29),Z5866,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2315 109),Z7085,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3101 u128 128)⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z4952 u12 12) u76 76),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1759,Z6212,Z1759,Z1759⟩,⟨(R u113 Z2508 113),(R Z7497 u83 83),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3359⟩,⟨⟨Z1134,(R (R Z5041 u12 12) u76 76),Z1134,Z1134⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6518,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u56 Z2748 56),(R Z7594 u83 83),(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4314,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1389,Z5652,Z1389,Z1389⟩,⟨Z2199,Z6840,Z2199,Z2199⟩,⟨Z3005,Z7803,Z3005,Z3005⟩⟩,⟨⟨Z478,Z4654,Z478,Z478⟩,⟨(R u29 Z1555 29),Z5984,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2332 45),Z7207,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3207 u128 128)⟩,⟨⟨Z929,(R (R Z4972 u12 12) u76 76),Z929,Z929⟩,⟨Z1815,Z6372,Z1815,Z1815⟩,⟨(R u49 Z2530 49),Z7515,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3456⟩,⟨⟨Z1167,Z5132,Z1167,Z1167⟩,⟨Z1974,Z6578,Z1974,Z1974⟩,⟨Z2787,Z7636,Z2787,Z2787⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4056 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u56 Z1216 56),Z5426,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R (R Z2052 u8 8) u39 39),Z6656,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u56 Z2852 56),Z7667,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z298,Z4404,Z298,Z298⟩,⟨(R (R Z1460 u76 76) u84 84),Z5737,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2243,Z6872,Z2243,Z2243⟩,Z3038⟩,⟨⟨Z556,Z4726,Z556,Z556⟩,⟨Z1606,Z6024,Z1606,Z1606⟩,⟨(R u45 Z2398 45),Z7309,(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R u64 Z3274 64)⟩,⟨⟨(R u20 Z1003 20),(R (R Z4997 u12 12) u76 76),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1837,(R Z6432 u83 83),Z1837,Z1837⟩,⟨(R u49 Z2590 49),Z7541,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4104 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1316,Z5500,Z1316,Z1316⟩,⟨(R u109 Z2128 109),Z6794,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2942,Z7709,Z2942,Z2942⟩⟩,⟨⟨(R u72 Z380 72),Z4491,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1492 93),Z5800,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2279,Z6977,Z2279,Z2279⟩,Z3080⟩,⟨⟨(R Z695 u16 16),(R (R Z4920 u12 12) u76 76),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1712,Z6140,Z1712,Z1712⟩,⟨(R u80 Z2474 80),Z7371,(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3323⟩,⟨⟨Z1108,(R (R Z5019 u12 12) u76 76),Z1108,Z1108⟩,⟨Z1860,Z6474,Z1860,Z1860⟩,⟨(R Z2678 u84 84),(R Z7571 u83 83),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4188,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1355,Z5601,Z1355,Z1355⟩,⟨Z2178,Z6820,Z2178,Z2178⟩,⟨Z2984,Z7749,Z2984,Z2984⟩⟩,⟨⟨(R u72 Z398 72),Z4552,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R u93 Z1527 93),Z5954,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2319 109),Z7089,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z4956 u12 12) u76 76),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1763,Z6246,Z1763,Z1763⟩,⟨(R u113 Z2512 113),Z7502,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3384⟩,⟨⟨Z1142,(R (R Z5046 u12 12) u76 76),Z1142,Z1142⟩,⟨Z1940,Z6540,Z1940,Z1940⟩,⟨Z2769,(R Z7608 u83 83),Z2769,Z2769⟩,Z3758⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4326,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R Z1408 u83 83),Z5695,(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨Z2219,Z6845,Z2219,Z2219⟩,⟨Z3020,Z7810,Z3020,Z3020⟩⟩,⟨⟨Z504,Z4668,Z504,Z504⟩,⟨(R u29 Z1565 29),Z5992,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2338 45),(R Z7215 u83 83),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u64 Z3216 64)⟩,⟨⟨(R Z933 u84 84),(R (R Z4977 u12 12) u76 76),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1821,Z6382,Z1821,Z1821⟩,⟨(R u113 Z2550 113),Z7522,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3463⟩,⟨⟨Z1184,Z5142,Z1184,Z1184⟩,⟨(R u103 Z2009 103),Z6592,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u103 Z2829 103),Z7640,(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3852⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3861,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1198,Z5160,Z1198,Z1198⟩,⟨(R u103 Z2024 103),Z6612,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R Z2835 u120 120),Z7646,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z247,Z4358,Z247,Z247⟩,⟨Z1417,Z5701,Z1417,Z1417⟩,⟨Z2229,Z6851,Z2229,Z2229⟩,⟨Z3025,Z7846,Z3025,Z3025⟩⟩,⟨⟨Z510,Z4686,Z510,Z510⟩,⟨(R u93 Z1580 93),Z6002,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2359 109),Z7232,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u20 Z992 20),(R (R Z4982 u12 12) u76 76),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1826,(R Z6406 u83 83),Z1826,Z1826⟩,⟨(R u113 Z2555 113),Z7527,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4074 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u72 Z1241 72),Z5455,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u103 (R u72 Z2063 72) 103),Z6674,(R u103 (R u72 Z2063 72) 103),(R u103 (R u72 Z2063 72) 103)⟩,⟨(R u64 (R u56 Z2857 56) 64),Z7680,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4422,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u29 Z1470 29),Z5745,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2253,Z6918,Z2253,Z2253⟩,Z3047⟩,⟨⟨(R Z562 u76 76),(R (R Z4906 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1643,Z6054,Z1643,Z1643⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7314,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,(R u64 (R u56 Z3279 56) 64)⟩,⟨⟨(R u20 Z1008 20),(R (R Z5003 u12 12) u76 76),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1848,Z6450,Z1848,Z1848⟩,⟨(R u113 Z2612 113),Z7547,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4118 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1328,Z5526,Z1328,Z1328⟩,⟨Z2152,Z6801,Z2152,Z2152⟩,⟨Z2965,Z7725,Z2965,Z2965⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),Z4506,(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨(R u93 Z1497 93),Z5815,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2291 u76 76),Z6996,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3088⟩,⟨⟨(R Z745 u16 16),(R (R Z4926 u12 12) u76 76),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1737,Z6156,Z1737,Z1737⟩,⟨(R u49 Z2492 49),(R Z7490 u83 83),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3328⟩,⟨⟨Z1118,(R (R Z5026 u12 12) u76 76),Z1118,Z1118⟩,⟨Z1865,Z6486,Z1865,Z1865⟩,⟨(R u113 Z2708 113),(R Z7578 u83 83),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4226,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1360,Z5620,Z1360,Z1360⟩,⟨Z2185,Z6829,Z2185,Z2185⟩,⟨Z2990,Z7770,Z2990,Z2990⟩⟩,⟨⟨(R u65 Z434 65),Z4600,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1532 93),Z5964,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2324 109),Z7165,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3158⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4963 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1791 u39 39),Z6354,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2517 113),Z7507,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3424⟩,⟨⟨Z1147,(R (R Z5055 u12 12) u76 76),Z1147,Z1147⟩,⟨Z1962,Z6550,Z1962,Z1962⟩,⟨Z2780,(R Z7618 u83 83),Z2780,Z2780⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z1202 20),Z5185,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u103 Z2028 103),Z6624,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u56 Z2844 56),Z7654,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u72 Z277 72),Z4370,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u20 Z1424 20),Z5712,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2236,Z6858,Z2236,Z2236⟩,Z3030⟩,⟨⟨Z525,Z4700,Z525,Z525⟩,⟨(R u93 Z1590 93),Z6010,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2363 109),Z7249,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u64 Z3267 64)⟩,⟨⟨(R u20 Z996 20),(R (R Z4988 u12 12) u76 76),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1830,(R Z6416 u83 83),Z1830,Z1830⟩,⟨Z2575,Z7532,Z2575,Z2575⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4081 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1281 93),Z5463,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u72 Z2071 72),Z6690,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2893,Z7694,Z2893,Z2893⟩⟩,⟨⟨(R u72 Z334 72),Z4458,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u93 Z1485 93),Z5752,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2267 u12 12),Z6949,(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3055⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4910 u12 12) u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1654 u128 128),Z6072,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z7326 u83 83),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,(R u64 Z3283 64)⟩,⟨⟨(R u93 Z1070 93),(R (R Z5009 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1853,Z6458,Z1853,Z1853⟩,⟨(R u56 (R u20 Z2646 20) 56),Z7555,(R u56 (R u20 Z2646 20) 56),(R u56 (R u20 Z2646 20) 56)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4142,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1344,Z5578,Z1344,Z1344⟩,⟨Z2165,(R Z6810 u83 83),Z2165,Z2165⟩,⟨Z2970,Z7735,Z2970,Z2970⟩⟩,⟨⟨(R u72 Z391 72),Z4518,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u29 Z1501 29),Z5860,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2299 45),(R Z7082 u83 83),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3098⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R Z4934 u12 12) u76 76),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1754,Z6200,Z1754,Z1754⟩,⟨(R u49 Z2505 49),(R Z7494 u83 83),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3352⟩,⟨⟨Z1125,(R (R Z5037 u12 12) u76 76),Z1125,Z1125⟩,⟨Z1870,Z6512,Z1870,Z1870⟩,⟨Z2731,(R Z7583 u83 83),Z2731,Z2731⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4246,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1380,Z5637,Z1380,Z1380⟩,⟨Z2189,Z6834,Z2189,Z2189⟩,⟨Z2996,Z7797,Z2996,Z2996⟩⟩,⟨⟨Z459,Z4614,Z459,Z459⟩,⟨(R u93 Z1536 93),(R Z5978 u83 83),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2329,Z7204,Z2329,Z2329⟩,Z3202⟩,⟨⟨Z926,(R (R Z4967 u12 12) u76 76),Z926,Z926⟩,⟨(R u103 Z1808 103),Z6366,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2525 49),Z7512,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3452⟩,⟨⟨Z1155,Z5097,Z1155,Z1155⟩,⟨Z1971,Z6572,Z1971,Z1971⟩,⟨(R Z2784 u120 120),Z7633,(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3885,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u56 Z1210 56),Z5263,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u56 Z2042 56),Z6636,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u64 (R u56 Z2849 56) 64),Z7662,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨(R u72 Z288 72),Z4394,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1443,Z5720,Z1443,Z1443⟩,⟨Z2240,Z6864,Z2240,Z2240⟩,Z3034⟩,⟨⟨Z550,Z4708,Z550,Z550⟩,⟨(R u93 Z1594 93),Z6018,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2386 45),Z7285,(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u64 Z3271 64)⟩,⟨⟨(R u20 Z1000 20),(R (R Z4993 u12 12) u76 76),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1834,(R Z6426 u83 83),Z1834,Z1834⟩,⟨(R u49 Z2587 49),Z7537,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4098 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1304,Z5479,Z1304,Z1304⟩,⟨(R u109 Z2116 109),Z6756,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2933 113),Z7705,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u103 Z344 103),Z4478,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1489 93),Z5769,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2273,Z6953,Z2273,Z2273⟩,(R u64 Z3065 64)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4916 u12 12) u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6084,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2457 u16 16),Z7337,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3319⟩,⟨⟨Z1095,(R (R Z5015 u12 12) u76 76),Z1095,Z1095⟩,⟨Z1857,Z6466,Z1857,Z1857⟩,⟨(R Z2675 u120 120),(R Z7567 u83 83),(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4170,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1349,Z5596,Z1349,Z1349⟩,⟨Z2175,(R Z6815 u83 83),Z2175,Z2175⟩,⟨Z2978,Z7744,Z2978,Z2978⟩⟩,⟨⟨(R u72 Z395 72),Z4542,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u29 Z1506 29),Z5867,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2316 109),Z7086,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3103 u128 128)⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R (R Z4953 u12 12) u76 76),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1760,Z6214,Z1760,Z1760⟩,⟨(R u113 Z2509 113),(R Z7498 u83 83),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3373⟩,⟨⟨Z1136,(R (R Z5042 u12 12) u76 76),Z1136,Z1136⟩,⟨Z1924,Z6534,Z1924,Z1924⟩,⟨(R u56 Z2749 56),(R Z7602 u83 83),(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z3729⟩⟩,⟨⟨⟨(R Z139 u83 83),Z4316,(R Z139 u83 83),(R Z139 u83 83)⟩,⟨Z1392,Z5657,Z1392,Z1392⟩,⟨Z2209,Z6841,Z2209,Z2209⟩,⟨Z3006,Z7804,Z3006,Z3006⟩⟩,⟨⟨(R Z483 u12 12),Z4656,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1556 29),Z5986,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2333 45),Z7209,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3208 u128 128)⟩,⟨⟨(R Z930 u84 84),(R (R Z4973 u12 12) u76 76),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1818,Z6374,Z1818,Z1818⟩,⟨(R u49 Z2531 49),Z7516,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3458⟩,⟨⟨Z1170,Z5133,Z1170,Z1170⟩,⟨Z1975,Z6580,Z1975,Z1975⟩,⟨(R u56 Z2796 56),Z7637,(R u56 Z2796 56),(R u56 Z2796 56)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4062 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u56 (R u20 Z1219 20) 56),Z5432,(R u56 (R u20 Z1219 20) 56),(R u56 (R u20 Z1219 20) 56)⟩,⟨(R u103 Z2057 103),Z6660,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u56 Z2853 56),Z7670,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z300,Z4410,Z300,Z300⟩,⟨(R Z1462 u76 76),Z5740,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2244,Z6876,Z2244,Z2244⟩,Z3042⟩,⟨⟨Z557,Z4728,Z557,Z557⟩,⟨(R u64 Z1624 64),Z6035,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u109 Z2409 109),Z7310,(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R u64 (R u56 Z3275 56) 64)⟩,⟨⟨(R u20 Z1004 20),(R (R Z4999 u12 12) u76 76),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1838,(R Z6434 u83 83),Z1838,Z1838⟩,⟨(R u49 Z2591 49),Z7542,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4110 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1317,Z5501,Z1317,Z1317⟩,⟨Z2133,Z6795,Z2133,Z2133⟩,⟨Z2946,Z7713,Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4492,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1493 93),Z5805,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2280,Z6979,Z2280,Z2280⟩,Z3081⟩,⟨⟨Z696,(R (R Z4922 u12 12) u76 76),Z696,Z696⟩,⟨Z1723,Z6148,Z1723,Z1723⟩,⟨(R u80 Z2476 80),Z7377,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3324⟩,⟨⟨Z1111,(R (R Z5020 u12 12) u76 76),Z1111,Z1111⟩,⟨Z1861,Z6476,Z1861,Z1861⟩,⟨(R (R Z2679 u84 84) u120 120),(R Z7572 u83 83),(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4198,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1356,Z5603,Z1356,Z1356⟩,⟨Z2180,Z6821,Z2180,Z2180⟩,⟨Z2985,Z7751,Z2985,Z2985⟩⟩,⟨⟨(R u80 (R u72 Z399 72) 80),Z4554,(R u80 (R u72 Z399 72) 80),(R u80 (R u72 Z399 72) 80)⟩,⟨(R u93 Z1528 93),Z5956,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2320 109),Z7093,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4957 u12 12) u76 76),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1765,Z6250,Z1765,Z1765⟩,⟨(R u113 Z2513 113),Z7503,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3385⟩,⟨⟨Z1143,(R (R Z5048 u12 12) u76 76),Z1143,Z1143⟩,⟨Z1943,Z6542,Z1943,Z1943⟩,⟨Z2770,(R Z7609 u83 83),Z2770,Z2770⟩,Z3759⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4334,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1412 u83 83),Z5696,(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨Z2220,Z6846,Z2220,Z2220⟩,⟨Z3021,Z7825,Z3021,Z3021⟩⟩,⟨⟨(R Z506 u76 76),Z4670,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1566 29),Z5994,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2339 45),(R Z7216 u83 83),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3237⟩,⟨⟨(R u20 Z941 20),(R (R Z4978 u12 12) u76 76),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1822,Z6386,Z1822,Z1822⟩,⟨(R u113 Z2551 113),Z7523,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3465⟩,⟨⟨Z1190,Z5143,Z1190,Z1190⟩,⟨(R u103 Z2010 103),Z6596,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u103 Z2830 103),Z7641,(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3866,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1199 u83 83),Z5163,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨(R u103 Z2025 103),Z6614,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u56 Z2841 56),Z7647,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z267,Z4362,Z267,Z267⟩,⟨(R u20 Z1418 20),Z5707,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2230,Z6853,Z2230,Z2230⟩,Z3026⟩,⟨⟨(R Z511 u76 76),Z4688,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1581 93),Z6004,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2360 109),Z7242,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3263⟩,⟨⟨(R u20 Z993 20),(R (R Z4984 u12 12) u76 76),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1827,(R Z6410 u83 83),Z1827,Z1827⟩,⟨(R u113 Z2556 113),Z7528,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3506⟩⟩,⟨⟨⟨Z35,(R (R Z4076 u12 12) u76 76),Z35,Z35⟩,⟨(R (R Z1249 u84 84) u120 120),Z5457,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u103 (R u72 Z2065 72) 103),Z6676,(R u103 (R u72 Z2065 72) 103),(R u103 (R u72 Z2065 72) 103)⟩,⟨(R u64 (R u56 Z2858 56) 64),Z7689,(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4442,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u29 Z1474 29),Z5746,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2254,(R Z6946 u83 83),Z2254,Z2254⟩,Z3051⟩,⟨⟨(R Z563 u76 76),(R (R Z4907 u12 12) u76 76),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u80 Z1644 80),Z6056,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u109 Z2420 109),(R Z7320 u83 83),(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R u64 Z3280 64)⟩,⟨⟨(R u20 Z1009 20),(R (R Z5005 u12 12) u76 76),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1849,Z6452,Z1849,Z1849⟩,⟨(R u113 Z2613 113),Z7549,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4120 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1330,Z5527,Z1330,Z1330⟩,⟨Z2156,Z6803,Z2156,Z2156⟩,⟨Z2967,Z7727,Z2967,Z2967⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4510,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u93 Z1498 93),Z5842,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2292 u76 76),Z7011,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3092⟩,⟨⟨(R Z747 u16 16),(R (R Z4928 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1749,Z6179,Z1749,Z1749⟩,⟨(R u49 Z2494 49),(R Z7491 u83 83),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3333⟩,⟨⟨Z1119,(R (R Z5027 u12 12) u76 76),Z1119,Z1119⟩,⟨Z1866,Z6500,Z1866,Z1866⟩,⟨(R u113 Z2713 113),(R Z7580 u83 83),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4236,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1368,Z5633,Z1368,Z1368⟩,⟨Z2186,Z6831,Z2186,Z2186⟩,⟨Z2991,Z7771,Z2991,Z2991⟩⟩,⟨⟨(R u65 Z441 65),Z4602,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1533 93),Z5966,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2325 109),Z7177,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u64 Z3169 64)⟩,⟨⟨Z883,(R (R Z4964 u12 12) u76 76),Z883,Z883⟩,⟨(R u103 Z1796 103),Z6356,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2519 113),Z7508,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3427⟩,⟨⟨Z1148,(R (R Z5056 u12 12) u76 76),Z1148,Z1148⟩,⟨Z1963,Z6552,Z1963,Z1963⟩,⟨(R Z2781 u120 120),(R Z7624 u83 83),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3877,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1203,Z5219,Z1203,Z1203⟩,⟨(R u103 Z2029 103),Z6630,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u56 Z2846 56),Z7655,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u72 Z285 72),Z4374,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1426,Z5715,Z1426,Z1426⟩,⟨Z2237,Z6860,Z2237,Z2237⟩,Z3031⟩,⟨⟨Z528,Z4702,Z528,Z528⟩,⟨(R u93 Z1591 93),Z6012,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2364 109),Z7257,(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R u64 Z3268 64)⟩,⟨⟨(R u20 Z997 20),(R (R Z4989 u12 12) u76 76),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1831,(R Z6418 u83 83),Z1831,Z1831⟩,⟨(R u49 Z2576 49),Z7533,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4082 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1286 93),Z5468,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2084 45),Z6694,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u49 Z2895 49),Z7697,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z4462,(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨(R u93 Z1486 93),Z5754,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2268 u12 12),Z6950,(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3056⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4912 u12 12) u76 76),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6078,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2424 109),(R Z7327 u83 83),(R u109 Z2424 109),(R u109 Z2424 109)⟩,(R u64 (R u56 Z3284 56) 64)⟩,⟨⟨(R u93 Z1076 93),(R (R Z5010 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1854,Z6460,Z1854,Z1854⟩,⟨(R u56 (R u20 Z2647 20) 56),Z7558,(R u56 (R u20 Z2647 20) 56),(R u56 (R u20 Z2647 20) 56)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4146,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1345,Z5579,Z1345,Z1345⟩,⟨Z2166,(R Z6811 u83 83),Z2166,Z2166⟩,⟨Z2972,Z7741,Z2972,Z2972⟩⟩,⟨⟨(R u72 Z392 72),Z4526,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u29 Z1502 29),Z5861,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2313 109),Z7083,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u80 Z807 80),(R (R Z4935 u12 12) u76 76),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1755,Z6204,Z1755,Z1755⟩,⟨(R u113 Z2506 113),(R Z7495 u83 83),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3353⟩,⟨⟨Z1132,(R (R Z5039 u12 12) u76 76),Z1132,Z1132⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6514,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2734,(R Z7589 u83 83),Z2734,Z2734⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4250,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1381,Z5644,Z1381,Z1381⟩,⟨Z2197,Z6836,Z2197,Z2197⟩,⟨Z2997,Z7798,Z2997,Z2997⟩⟩,⟨⟨Z465,Z4618,Z465,Z465⟩,⟨Z1553,(R Z5980 u83 83),Z1553,Z1553⟩,⟨(R u45 Z2330 45),Z7205,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3205 u128 128)⟩,⟨⟨Z927,(R (R Z4968 u12 12) u76 76),Z927,Z927⟩,⟨(R u103 Z1809 103),Z6368,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2527 49),Z7513,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3454⟩,⟨⟨Z1158,Z5110,Z1158,Z1158⟩,⟨Z1972,Z6574,Z1972,Z1972⟩,⟨Z2785,Z7634,Z2785,Z2785⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4050 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z1212 20),Z5304,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u56 Z2044 56),Z6638,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 Z2850 56),Z7663,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u72 Z289 72),Z4395,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1446,Z5722,Z1446,Z1446⟩,⟨Z2241,Z6866,Z2241,Z2241⟩,Z3035⟩,⟨⟨Z551,Z4722,Z551,Z551⟩,⟨(R u93 Z1595 93),Z6020,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2394 45),(R Z7307 u83 83),(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R u64 (R u56 Z3272 56) 64)⟩,⟨⟨(R u20 Z1001 20),(R (R Z4995 u12 12) u76 76),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1835,(R Z6428 u83 83),Z1835,Z1835⟩,⟨(R u49 Z2588 49),Z7539,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4100 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1307,Z5489,Z1307,Z1307⟩,⟨(R u109 Z2121 109),Z6768,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2934 113),Z7706,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u103 Z345 103),Z4486,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1490 93),Z5781,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2274,Z6954,Z2274,Z2274⟩,Z3066⟩,⟨⟨Z671,(R (R Z4918 u12 12) u76 76),Z671,Z671⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6086,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u80 Z2468 80),Z7338,(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3320⟩,⟨⟨Z1096,(R (R Z5016 u12 12) u76 76),Z1096,Z1096⟩,⟨Z1858,Z6470,Z1858,Z1858⟩,⟨(R (R Z2676 u84 84) u120 120),(R Z7568 u83 83),(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4180,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1353,Z5598,Z1353,Z1353⟩,⟨Z2176,Z6818,Z2176,Z2176⟩,⟨Z2979,Z7746,Z2979,Z2979⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),Z4546,(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨(R u29 Z1507 29),Z5868,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2317 109),Z7087,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3104 u128 128)⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R (R Z4954 u12 12) u76 76),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1761,Z6218,Z1761,Z1761⟩,⟨(R u113 Z2510 113),(R Z7499 u83 83),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3375⟩,⟨⟨Z1137,(R (R Z5044 u12 12) u76 76),Z1137,Z1137⟩,⟨Z1936,Z6536,Z1936,Z1936⟩,⟨(R u56 Z2750 56),(R Z7605 u83 83),(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z3730⟩⟩,⟨⟨⟨Z141,Z4318,Z141,Z141⟩,⟨Z1396,Z5678,Z1396,Z1396⟩,⟨Z2212,Z6842,Z2212,Z2212⟩,⟨Z3009,Z7806,Z3009,Z3009⟩⟩,⟨⟨Z491,Z4662,Z491,Z491⟩,⟨(R u29 Z1557 29),Z5988,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2334 45),Z7210,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3209⟩,⟨⟨(R Z931 u84 84),(R (R Z4974 u12 12) u76 76),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1819,Z6378,Z1819,Z1819⟩,⟨(R u49 Z2532 49),Z7517,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3460⟩,⟨⟨Z1178,Z5138,Z1178,Z1178⟩,⟨Z1976,Z6584,Z1976,Z1976⟩,⟨(R u103 Z2827 103),Z7638,(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4066 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1229,Z5438,Z1229,Z1229⟩,⟨(R u103 Z2058 103),Z6662,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u64 (R u56 Z2854 56) 64),Z7673,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z314,Z4412,Z314,Z314⟩,⟨(R (R Z1463 u76 76) u84 84),Z5741,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨Z2245,Z6887,Z2245,Z2245⟩,Z3043⟩,⟨⟨(R Z559 u76 76),Z4730,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R Z1627 u16 16),Z6046,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7311,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,(R u64 Z3276 64)⟩,⟨⟨(R u20 Z1005 20),(R (R Z5000 u12 12) u76 76),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1845,(R Z6436 u83 83),Z1845,Z1845⟩,⟨(R u113 Z2602 113),Z7543,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4112 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1322,Z5502,Z1322,Z1322⟩,⟨Z2136,Z6798,Z2136,Z2136⟩,⟨Z2958,Z7715,Z2958,Z2958⟩⟩,⟨⟨(R u72 Z382 72),Z4494,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u93 Z1494 93),Z5808,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2282,Z6982,Z2282,Z2282⟩,Z3082⟩,⟨⟨Z714,(R (R Z4923 u12 12) u76 76),Z714,Z714⟩,⟨Z1734,Z6150,Z1734,Z1734⟩,⟨(R u80 Z2479 80),Z7378,(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3325⟩,⟨⟨Z1114,(R (R Z5022 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1862,Z6478,Z1862,Z1862⟩,⟨(R (R Z2680 u84 84) u120 120),(R Z7573 u83 83),(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4202,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1357,Z5612,Z1357,Z1357⟩,⟨Z2182,Z6822,Z2182,Z2182⟩,⟨Z2987,Z7757,Z2987,Z2987⟩⟩,⟨⟨(R u72 Z402 72),Z4584,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R u93 Z1529 93),Z5958,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2321 109),(R Z7099 u83 83),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4959 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1787 u39 39),Z6272,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2514 113),Z7504,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3413⟩,⟨⟨Z1144,(R (R Z5049 u12 12) u76 76),Z1144,Z1144⟩,⟨Z1947,Z6544,Z1947,Z1947⟩,⟨Z2777,(R Z7612 u83 83),Z2777,Z2777⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4336,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1413,Z5697,Z1413,Z1413⟩,⟨Z2223,Z6848,Z2223,Z2223⟩,⟨Z3022,Z7833,Z3022,Z3022⟩⟩,⟨⟨(R Z507 u76 76),Z4672,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1567 29),Z5996,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2356 109),(R Z7219 u83 83),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3258 u128 128)⟩,⟨⟨Z962,(R (R Z4979 u12 12) u76 76),Z962,Z962⟩,⟨Z1823,Z6394,Z1823,Z1823⟩,⟨(R u113 Z2552 113),Z7524,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3500⟩,⟨⟨(R Z1195 u83 83),Z5147,(R Z1195 u83 83),(R Z1195 u83 83)⟩,⟨(R u103 Z2013 103),Z6604,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2831,Z7643,Z2831,Z2831⟩,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1200 u83 83),Z5175,(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨(R u103 Z2026 103),Z6616,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u64 (R u56 Z2842 56) 64),Z7648,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨(R Z270 u8 8),Z4366,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1420,Z5708,Z1420,Z1420⟩,⟨Z2232,Z6856,Z2232,Z2232⟩,Z3028⟩,⟨⟨Z512,Z4692,Z512,Z512⟩,⟨(R u93 Z1582 93),Z6006,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2361 109),Z7246,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u64 Z3265 64)⟩,⟨⟨(R u20 Z994 20),(R (R Z4985 u12 12) u76 76),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1828,(R Z6412 u83 83),Z1828,Z1828⟩,⟨(R u113 Z2557 113),Z7529,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4078 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1254,Z5458,Z1254,Z1254⟩,⟨Z2067,Z6678,Z2067,Z2067⟩,⟨(R u56 Z2859 56),Z7690,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z4450,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u29 Z1483 29),Z5750,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2263,Z6947,Z2263,Z2263⟩,Z3052⟩,⟨⟨Z564,(R (R Z4908 u12 12) u76 76),Z564,Z564⟩,⟨(R u80 Z1646 80),Z6062,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u109 Z2421 109),(R Z7321 u83 83),(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R u64 (R u56 Z3281 56) 64)⟩,⟨⟨(R u20 Z1015 20),(R (R Z5006 u12 12) u76 76),(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1850,Z6454,Z1850,Z1850⟩,⟨(R u113 Z2615 113),Z7550,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4122,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1335,Z5542,Z1335,Z1335⟩,⟨Z2159,(R Z6806 u83 83),Z2159,Z2159⟩,⟨Z2968,Z7733,Z2968,Z2968⟩⟩,⟨⟨(R u72 Z389 72),Z4512,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R u93 Z1499 93),Z5844,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2293 u76 76),Z7029,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3093⟩,⟨⟨(R Z748 u16 16),(R (R Z4930 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1750,(R Z6182 u83 83),Z1750,Z1750⟩,⟨(R u49 Z2496 49),(R Z7492 u83 83),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3337⟩,⟨⟨Z1121,(R (R Z5028 u12 12) u76 76),Z1121,Z1121⟩,⟨Z1867,Z6504,Z1867,Z1867⟩,⟨(R u113 Z2719 113),(R Z7581 u83 83),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4242,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1369,Z5635,Z1369,Z1369⟩,⟨Z2187,Z6832,Z2187,Z2187⟩,⟨Z2993,Z7776,Z2993,Z2993⟩⟩,⟨⟨(R u65 Z447 65),Z4604,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1534 93),Z5968,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2326 109),(R Z7202 u83 83),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3183⟩,⟨⟨(R u20 Z894 20),(R (R Z4965 u12 12) u76 76),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u103 Z1797 103),Z6358,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2521 113),Z7509,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3430⟩,⟨⟨Z1149,Z5068,Z1149,Z1149⟩,⟨Z1967,Z6554,Z1967,Z1967⟩,⟨(R Z2782 u120 120),(R Z7625 u83 83),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u56 Z1205 56),Z5230,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2030,Z6632,Z2030,Z2030⟩,⟨(R u56 Z2847 56),Z7660,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u72 Z286 72),Z4378,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u20 Z1428 20),Z5718,(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨Z2238,Z6861,Z2238,Z2238⟩,Z3032⟩,⟨⟨Z531,Z4704,Z531,Z531⟩,⟨(R u93 Z1592 93),Z6014,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2365 109),Z7266,(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R u64 (R u56 Z3269 56) 64)⟩,⟨⟨(R u20 Z998 20),(R (R Z4990 u12 12) u76 76),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1832,(R Z6420 u83 83),Z1832,Z1832⟩,⟨(R u49 Z2578 49),Z7534,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4094 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1287 93),Z5474,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2110 109),Z6754,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2921 113),Z7700,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4466,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R u93 Z1487 93),Z5756,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2269,Z6951,Z2269,Z2269⟩,(R u64 Z3058 64)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4914 u12 12) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6080,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2435,(R Z7330 u83 83),Z2435,Z2435⟩,Z3317⟩,⟨⟨(R u93 Z1077 93),(R (R Z5011 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1855,Z6462,Z1855,Z1855⟩,⟨Z2662,Z7559,Z2662,Z2662⟩,Z3632⟩⟩,⟨⟨⟨Z87,Z4162,Z87,Z87⟩,⟨Z1347,Z5580,Z1347,Z1347⟩,⟨Z2171,(R Z6812 u83 83),Z2171,Z2171⟩,⟨Z2973,Z7742,Z2973,Z2973⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),Z4532,(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨(R u29 Z1503 29),Z5862,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2314 109),Z7084,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z4936 u12 12) u76 76),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1756,Z6210,Z1756,Z1756⟩,⟨(R u113 Z2507 113),(R Z7496 u83 83),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3355⟩,⟨⟨Z1133,(R (R Z5040 u12 12) u76 76),Z1133,Z1133⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6516,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2742,(R Z7592 u83 83),Z2742,Z2742⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4252,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1383,Z5645,Z1383,Z1383⟩,⟨Z2198,Z6839,Z2198,Z2198⟩,⟨Z2999,Z7800,Z2999,Z2999⟩⟩,⟨⟨Z476,Z4652,Z476,Z476⟩,⟨(R u29 Z1554 29),Z5982,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2331 45),Z7206,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3206 u128 128)⟩,⟨⟨Z928,(R (R Z4970 u12 12) u76 76),Z928,Z928⟩,⟨(R u103 Z1810 103),Z6370,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2528 49),Z7514,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3455⟩,⟨⟨Z1160,Z5122,Z1160,Z1160⟩,⟨Z1973,Z6576,Z1973,Z1973⟩,⟨(R Z2786 u120 120),Z7635,(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4054 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u56 (R u20 Z1214 20) 56),Z5305,(R u56 (R u20 Z1214 20) 56),(R u56 (R u20 Z1214 20) 56)⟩,⟨(R u56 Z2047 56),Z6654,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u64 (R u56 Z2851 56) 64),Z7664,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨Z291,Z4402,Z291,Z291⟩,⟨Z1452,Z5724,Z1452,Z1452⟩,⟨Z2242,Z6869,Z2242,Z2242⟩,Z3037⟩,⟨⟨Z555,Z4724,Z555,Z555⟩,⟨Z1604,Z6022,Z1604,Z1604⟩,⟨(R u45 Z2395 45),Z7308,(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R u64 (R u56 Z3273 56) 64)⟩,⟨⟨(R u20 Z1002 20),(R (R Z4996 u12 12) u76 76),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1836,(R Z6430 u83 83),Z1836,Z1836⟩,⟨(R u49 Z2589 49),Z7540,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4102 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1311,Z5494,Z1311,Z1311⟩,⟨(R u109 Z2122 109),(R Z6793 u83 83),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2939 113),Z7707,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u103 Z346 103),Z4490,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1491 93),Z5797,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2276,(R Z6960 u83 83),Z2276,Z2276⟩,Z3068⟩,⟨⟨(R Z694 u16 16),(R (R Z4919 u12 12) u76 76),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6118 u83 83),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u80 Z2470 80),Z7341,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3321⟩,⟨⟨Z1107,(R (R Z5018 u12 12) u76 76),Z1107,Z1107⟩,⟨Z1859,Z6472,Z1859,Z1859⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z7570 u83 83),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4186,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1354,Z5599,Z1354,Z1354⟩,⟨Z2177,Z6819,Z2177,Z2177⟩,⟨Z2983,Z7748,Z2983,Z2983⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4550,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u29 Z1508 29),Z5872,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2318 109),Z7088,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u80 Z819 80),(R (R Z4955 u12 12) u76 76),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1762,(R Z6242 u83 83),Z1762,Z1762⟩,⟨(R u113 Z2511 113),Z7501,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3382⟩,⟨⟨Z1140,(R (R Z5045 u12 12) u76 76),Z1140,Z1140⟩,⟨Z1937,Z6538,Z1937,Z1937⟩,⟨Z2768,(R Z7606 u83 83),Z2768,Z2768⟩,Z3756⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z4322,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R Z1407 u83 83),Z5691,(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨Z2217,Z6843,Z2217,Z2217⟩,⟨Z3018,Z7808,Z3018,Z3018⟩⟩,⟨⟨Z502,Z4666,Z502,Z502⟩,⟨(R u29 Z1564 29),Z5990,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2336 45),Z7211,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3211⟩,⟨⟨(R Z932 u84 84),(R (R Z4976 u12 12) u76 76),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1820,Z6380,Z1820,Z1820⟩,⟨(R u113 Z2549 113),Z7519,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3462⟩,⟨⟨Z1183,Z5141,Z1183,Z1183⟩,⟨(R u103 Z2004 103),Z6588,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2828,Z7639,Z2828,Z2828⟩,Z3850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4069 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u72 Z1230 72),Z5452,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u103 (R u72 Z2060 72) 103),Z6664,(R u103 (R u72 Z2060 72) 103),(R u103 (R u72 Z2060 72) 103)⟩,⟨(R u64 (R u56 Z2855 56) 64),Z7674,(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨(R Z321 u8 8),Z4414,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R (R Z1464 u76 76) u84 84),Z5742,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨Z2247,Z6903,Z2247,Z2247⟩,Z3044⟩,⟨⟨(R Z560 u76 76),Z4732,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u80 Z1638 80),(R Z6050 u83 83),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 Z2411 109),Z7312,(R u109 Z2411 109),(R u109 Z2411 109)⟩,(R u64 Z3277 64)⟩,⟨⟨(R u20 Z1006 20),(R (R Z5001 u12 12) u76 76),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1846,(R Z6438 u83 83),Z1846,Z1846⟩,⟨(R u113 Z2603 113),Z7544,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4114 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1323,Z5508,Z1323,Z1323⟩,⟨Z2150,Z6799,Z2150,Z2150⟩,⟨Z2959,Z7718,Z2959,Z2959⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4496,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1495 93),Z5809,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2285,Z6985,Z2285,Z2285⟩,Z3086⟩,⟨⟨Z722,(R (R Z4924 u12 12) u76 76),Z722,Z722⟩,⟨Z1735,Z6152,Z1735,Z1735⟩,⟨(R Z2482 u128 128),Z7379,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3326⟩,⟨⟨Z1116,(R (R Z5023 u12 12) u76 76),Z1116,Z1116⟩,⟨Z1863,Z6480,Z1863,Z1863⟩,⟨Z2681,(R Z7575 u83 83),Z2681,Z2681⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4206,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1358,Z5615,Z1358,Z1358⟩,⟨Z2183,Z6823,Z2183,Z2183⟩,⟨Z2988,Z7761,Z2988,Z2988⟩⟩,⟨⟨Z406,Z4593,Z406,Z406⟩,⟨(R u93 Z1530 93),Z5960,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2322 109),Z7110,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4960 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1788 u39 39),(R Z6350 u83 83),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2515 113),Z7505,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3417⟩,⟨⟨Z1145,(R (R Z5050 u12 12) u76 76),Z1145,Z1145⟩,⟨Z1950,Z6546,Z1950,Z1950⟩,⟨Z2778,(R Z7613 u83 83),Z2778,Z2778⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4350,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1414,Z5699,Z1414,Z1414⟩,⟨Z2224,Z6849,Z2224,Z2224⟩,⟨Z3023,Z7835,Z3023,Z3023⟩⟩,⟨⟨(R Z508 u76 76),Z4676,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1568 29),Z5998,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2357 109),Z7230,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u20 Z990 20),(R (R Z4980 u12 12) u76 76),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1824,(R Z6402 u83 83),Z1824,Z1824⟩,⟨(R u113 Z2553 113),Z7525,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3501⟩,⟨⟨(R Z1196 u83 83),Z5158,(R Z1196 u83 83),(R Z1196 u83 83)⟩,⟨(R u103 Z2022 103),Z6608,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2832 103),Z7644,(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3856⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21948 ok21948)
