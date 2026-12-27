import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s25766 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954875284275494988) (lf 57349) (lf 57349)) (node (lf 93091568025198314593337380) (lf 138550143451260) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1810587) (lf 1130504671472320532) (lf 1810587) (lf 1810587)) (node (lf 1720444884832075870) (lf 891820484265033796) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 13490004103) (lf 11677581340) (lf 13490004103) (lf 13490004103)) (node (lf 1564827) (lf 900819992709759030) (lf 1564827) (lf 1564827)) (node (lf 1876069) (lf 1130533261190987832) (lf 1876069) (lf 1876069)) (lf 3359031)) (node (node (lf 47832447049751) (lf 11543363614) (lf 47832447049751) (lf 47832447049751)) (node (lf 963880284776317062) (lf 954863182198456374) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 139104127639757) (lf 1130537662727225452) (lf 139104127639757) (lf 139104127639757)) (lf 3424633)) (node (node (lf 100616656707719) (lf 11544100960) (lf 100616656707719) (lf 100616656707719)) (node (lf 12322920488879339946054) (lf 1130511267736879112) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 9150688575524852891828) (lf 1153022669206519822) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 11544101027))) (node (node (node (lf 1597587) (lf 963886881576763476) (lf 1597587) (lf 1597587)) (node (lf 1499191) (lf 100067101638710) (lf 1499191) (lf 1499191)) (node (lf 6241820749) (lf 1130494776001740822) (lf 6241820749) (lf 6241820749)) (node (lf 3285391) (lf 140751448621126) (lf 3285391) (lf 3285391))) (node (node (lf 5167620109) (lf 100062001020956) (lf 5167620109) (lf 5167620109)) (node (lf 16980091061) (lf 1117004869451841612) (lf 16980091061) (lf 16980091061)) (node (lf 15906676933) (lf 140750642962500) (lf 15906676933) (lf 15906676933)) (lf 3162439)) (node (node (lf 12416360585) (lf 139649654702110) (lf 12416360585) (lf 12416360585)) (node (lf 12101532535098123517960) (lf 9298113888429124780108) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 8523735119) (lf 1153011673687425032) (lf 8523735119) (lf 8523735119)) (lf 3506559)) (node (node (lf 128105521160329) (lf 918833291304992820) (lf 128105521160329) (lf 128105521160329)) (node (lf 46734814781461) (lf 140754333794312) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114652855) (lf 1153011674626949142) (lf 17114652855) (lf 17114652855)) (lf 13087654060))) (node (node (node (lf 13221568645) (lf 112155286552604) (lf 13221568645) (lf 13221568645)) (node (lf 171531867463734) (lf 1144026467081896012) (lf 171531867463734) (lf 171531867463734)) (node (lf 8523604055) (lf 114360216412196) (lf 8523604055) (lf 8523604055)) (node (lf 3195157) (lf 140753864622196) (lf 3195157) (lf 3195157))) (node (node (lf 9597698182) (lf 138546787237916) (lf 9597698182) (lf 9597698182)) (node (lf 1597507) (lf 1144031964774252630) (lf 1597507) (lf 1597507)) (node (lf 1958119) (lf 140750776918086) (lf 1958119) (lf 1958119)) (lf 3539285)) (node (node (lf 352291) (lf 954875276826345502) (lf 352291) (lf 352291)) (node (lf 1663051) (lf 1144052852273938510) (lf 1663051) (lf 1663051)) (node (lf 1990867) (lf 140751448113160) (lf 1990867) (lf 1990867)) (lf 109964249595932)) (node (node (lf 103915460010125) (lf 1135017068535447624) (lf 103915460010125) (lf 103915460010125)) (node (lf 1098995421161226388) (lf 1044920335097200652) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1693419987324829752) (lf 1153030367264423972) (lf 1693419987324829752) (lf 1693419987324829752)) (lf 11544060000))) (node (node (node (lf 4764917767) (lf 138549740404764) (lf 4764917767) (lf 4764917767)) (node (lf 1515689) (lf 136350985551968) (lf 1515689) (lf 1515689)) (node (lf 106994141370981130044981282) (lf 138002669289510) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522847)) (node (node (lf 29139004465171) (lf 11544100894) (lf 29139004465171) (lf 29139004465171)) (node (lf 117111747322053) (lf 9371900851529957670964) (lf 117111747322053) (lf 117111747322053)) (node (lf 1117020816129425608) (lf 129752774836312) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3490145)) (node (node (lf 125906229469349) (lf 1117010363385823262) (lf 125906229469349) (lf 125906229469349)) (node (lf 121510062301381) (lf 9372081032898448162936) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104664576213) (lf 1153022669072302092) (lf 139104664576213) (lf 139104664576213)) (lf 11543011358)) (node (node (lf 1466419) (lf 1135024765116842070) (lf 1466419) (lf 1466419)) (node (lf 53332287348809) (lf 1130511268139532302) (lf 53332287348809) (lf 53332287348809)) (node (lf 2089211) (lf 140748629147686) (lf 2089211) (lf 2089211)) (lf 139651064381566)))) (node (node (node (node (lf 1106053) (lf 1144026463994478659) (lf 1106053) (lf 1106053)) (node (lf 134702322573477) (lf 918833291573428276) (lf 134702322573477) (lf 134702322573477)) (node (lf 1826971) (lf 1130512368053829652) (lf 1826971) (lf 1826971)) (node (lf 17249067247) (lf 1044949475913433156) (lf 17249067247) (lf 17249067247))) (node (node (lf 900812293645844612) (lf 136351119769628) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 2056371) (lf 100067235856438) (lf 2056371) (lf 2056371)) (node (lf 7047258149) (lf 1130512371275055172) (lf 7047258149) (lf 7047258149)) (lf 3277113)) (node (node (lf 12282159239) (lf 136350985551902) (lf 12282159239) (lf 12282159239)) (node (lf 1646665) (lf 9150539923744552026166) (lf 1646665) (lf 1646665)) (node (lf 139104127590573) (lf 140754334629998) (lf 139104127590573) (lf 139104127590573)) (lf 3219847)) (node (node (lf 8486322024707362447522) (lf 98967724818484) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14027423944) (lf 138002669043720) (lf 14027423944) (lf 14027423944)) (node (lf 16712098007) (lf 1098992667818098702) (lf 16712098007) (lf 16712098007)) (lf 109962438402120))) (node (node (node (lf 1409359877) (lf 1144031961552699459) (lf 1409359877) (lf 1409359877)) (node (lf 101717107859607) (lf 918844286689706056) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241755165) (lf 138002669158422) (lf 6241755165) (lf 6241755165)) (node (lf 3350935) (lf 1153055658313941062) (lf 3350935) (lf 3350935))) (node (node (lf 112159649513604) (lf 954873077803057180) (lf 112159649513604) (lf 112159649513604)) (node (lf 8523341879) (lf 117659421818958) (lf 8523341879) (lf 8523341879)) (node (lf 15369543845) (lf 138002669551686) (lf 15369543845) (lf 15369543845)) (lf 3342663)) (node (node (lf 253979) (lf 963869282075574302) (lf 253979) (lf 253979)) (node (lf 128107132035271) (lf 9371909871923351961676) (lf 128107132035271) (lf 128107132035271)) (node (lf 1144045712696983726) (lf 7305793433487435923464) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 4496539676)) (node (node (lf 8560118005452542083208) (lf 900819992307105846) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 64327403610133) (lf 698140415009931276) (lf 64327403610133) (lf 64327403610133)) (node (lf 1144050661036179638) (lf 1153030366324899862) (lf 1144050661036179638) (lf 1144050661036179638)) (lf 109962706092099))) (node (node (node (lf 11074183301) (lf 6442696732) (lf 11074183301) (lf 11074183301)) (node (lf 12416639157) (lf 136350985551950) (lf 12416639157) (lf 12416639157)) (node (lf 8523603999) (lf 1044925283906158628) (lf 8523603999) (lf 8523603999)) (lf 3326231)) (node (node (lf 95667109314694) (lf 1135023662652096540) (lf 95667109314694) (lf 95667109314694)) (node (lf 680003) (lf 1135043457217167480) (lf 680003) (lf 680003)) (node (lf 1892519) (lf 127557308735592) (lf 1892519) (lf 1892519)) (lf 3211609)) (node (node (lf 1400995) (lf 1135019264605519902) (lf 1400995) (lf 1400995)) (node (lf 13758980235) (lf 1144030862041153620) (lf 13758980235) (lf 13758980235)) (node (lf 68727329415253) (lf 1153052355618258952) (lf 68727329415253) (lf 68727329415253)) (lf 116561319460892)) (node (node (lf 1062944631225090188) (lf 1117004869049188428) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48934106587207) (lf 1130534357749841932) (lf 48934106587207) (lf 48934106587207)) (node (lf 17249018089) (lf 1071971071530221604) (lf 17249018089) (lf 17249018089)) (lf 138550009159804))) (node (node (node (lf 11208302727) (lf 100067101294620) (lf 11208302727) (lf 11208302727)) (node (lf 516157) (lf 1144050656337707128) (lf 516157) (lf 516157)) (node (lf 1876163) (lf 1130533259983028262) (lf 1876163) (lf 1876163)) (lf 3309861)) (node (node (lf 10182981046450943836164) (lf 112161460944926) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 7822338331541218279556) (lf 1135006070466150452) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1117020816129196200) (lf 138005084799064) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3309923)) (node (node (lf 8412526040113757855906) (lf 138546787385374) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 121510062301325) (lf 698136016694919176) (lf 121510062301325) (lf 121510062301325)) (node (lf 139104933028053) (lf 1098992667683880972) (lf 139104933028053) (lf 139104933028053)) (lf 112163272884254)) (node (node (lf 16308936883) (lf 1135043456814514296) (lf 16308936883) (lf 16308936883)) (node (lf 66526963769429) (lf 85221681332238) (lf 66526963769429) (lf 66526963769429)) (node (lf 14020088513050675347548) (lf 1153029269094957112) (lf 14020088513050675347548) (lf 14020088513050675347548)) (lf 107214464090164)))) (node (node (node (node (lf 1597573) (lf 117660831105102) (lf 1597573) (lf 1597573)) (node (lf 134702591025301) (lf 98967590010932) (lf 134702591025301) (lf 134702591025301)) (node (lf 2056395) (lf 137998642118676) (lf 2056395) (lf 2056395)) (node (lf 17249067261) (lf 1044942872669519940) (lf 17249067261) (lf 17249067261))) (node (node (lf 9597722763) (lf 98961281417244) (lf 9597722763) (lf 9597722763)) (node (lf 9224227824150015983770) (lf 918844286823923784) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7852564549) (lf 138001863344196) (lf 7852564549) (lf 7852564549)) (lf 3522875)) (node (node (lf 1237141) (lf 100067235512350) (lf 1237141) (lf 1237141)) (node (lf 57730333745223) (lf 1116992771199860790) (lf 57730333745223) (lf 57730333745223)) (node (lf 1135037413930598572) (lf 630578720528236552) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3441021)) (node (node (lf 101716168335525) (lf 116559910862932) (lf 101716168335525) (lf 101716168335525)) (node (lf 14027423944) (lf 1130531058946473992) (lf 14027423944) (lf 14027423944)) (node (lf 17114800311) (lf 1153022669609173012) (lf 17114800311) (lf 17114800311)) (lf 116561320149076))) (node (node (node (lf 2483134469) (lf 139648916504672) (lf 2483134469) (lf 2483134469)) (node (lf 12282388631) (lf 1135017068803883080) (lf 12282388631) (lf 12282388631)) (node (lf 16980353229) (lf 1130534358420930582) (lf 16980353229) (lf 16980353229)) (node (lf 3514795) (lf 17181573208) (lf 3514795) (lf 3514795))) (node (node (lf 112161729912964) (lf 954875276826345500) (lf 112161729912964) (lf 112161729912964)) (node (lf 2089151) (lf 139649654702158) (lf 2089151) (lf 2089151)) (node (lf 7047274535) (lf 1130531063107223622) (lf 7047274535) (lf 7047274535)) (lf 3391821)) (node (node (lf 10478164980977407000588) (lf 1144013269854748702) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 114912455598217) (lf 9298276018015710412876) (lf 114912455598217) (lf 114912455598217)) (node (lf 1144045712696983726) (lf 1153029265873731592) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 11544059932)) (node (node (lf 1342130965958639626) (lf 1116992774421282870) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 134704470319301) (lf 828747552983023628) (lf 134704470319301) (lf 134704470319301)) (node (lf 1144047361695858870) (lf 1153055655092715542) (lf 1144047361695858870) (lf 1144047361695858870)) (lf 112163273670732))) (node (node (node (lf 1006706695) (lf 11544100892) (lf 1006706695) (lf 1006706695)) (node (lf 16711622839) (lf 116559776055380) (lf 16711622839) (lf 16711622839)) (node (lf 1585320401457348696) (lf 1130534359360454692) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3473693)) (node (node (lf 106505) (lf 1135024762163740700) (lf 106505) (lf 106505)) (node (lf 1728707) (lf 819754094670823476) (lf 1728707) (lf 1728707)) (node (lf 13282196222757368004680) (lf 130855843618926) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3391835)) (node (node (lf 1315106070263537698) (lf 6443089950) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 12249124504285601153092) (lf 1117010363385905238) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 66528305913909) (lf 1152999579327774732) (lf 66528305913909) (lf 66528305913909)) (lf 13087014940)) (node (node (lf 96218744414351) (lf 11275075662) (lf 96218744414351) (lf 96218744414351)) (node (lf 12617996333166656897046) (lf 698139315632504846) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 141303956283577) (lf 1153051257985663012) (lf 141303956283577) (lf 141303956283577)) (lf 109964250431560))) (node (node (node (lf 13355835527) (lf 117659287601180) (lf 13355835527) (lf 13355835527)) (node (lf 94905178124558540946620442) (lf 918833291707646004) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1892547) (lf 140754334040102) (lf 1892547) (lf 1892547)) (lf 3260711)) (node (node (lf 12147925125) (lf 136350717116446) (lf 12147925125) (lf 12147925125)) (node (lf 1630279) (lf 9372080995515052818484) (lf 1630279) (lf 1630279)) (node (lf 15906726091) (lf 1130533264412213352) (lf 15906726091) (lf 15906726091)) (lf 3309929)) (node (node (lf 1368103) (lf 1144052852273938462) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898132676) (lf 1130485978969063432) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136905641074869) (lf 1153055654421626892) (lf 136905641074869) (lf 136905641074869)) (lf 117653516083230)) (node (node (lf 8929043885775664726162) (lf 100067236479030) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 761939) (lf 1071941932995690510) (lf 761939) (lf 761939)) (node (lf 114852565098911132447113276) (lf 1062963873617641528) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (lf 954873085252239432)))) (node (node (node (node (lf 1597575) (lf 138546787237955) (lf 1597575) (lf 1597575)) (node (lf 9002857885867424759956) (lf 900819992575541302) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510321749) (lf 1130537656821645332) (lf 6510321749) (lf 6510321749)) (node (lf 3187075) (lf 1153051260133146692) (lf 3187075) (lf 3187075))) (node (node (lf 7453250302387237781643) (lf 1116991671687872540) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1548469) (lf 1144024268192858184) (lf 1548469) (lf 1548469)) (node (lf 16443580645) (lf 1130533261996294212) (lf 16443580645) (lf 16443580645)) (lf 3195205)) (node (node (lf 1515671) (lf 117659421818910) (lf 1515671) (lf 1515671)) (node (lf 48933166948361) (lf 9372080996614564446262) (lf 48933166948361) (lf 48933166948361)) (node (lf 1135037413527748780) (lf 1152999579059339272) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3383707)) (node (node (lf 128104447402121) (lf 138550143418492) (lf 128104447402121) (lf 128104447402121)) (node (lf 14295916691) (lf 1130534357481406472) (lf 14295916691) (lf 14295916691)) (node (lf 17114751191) (lf 1098992668220751892) (lf 17114751191) (lf 17114751191)) (lf 138549740724348))) (node (node (node (lf 4630814725) (lf 11542970396) (lf 4630814725) (lf 4630814725)) (node (lf 1515577) (lf 963882481986748492) (lf 1515577) (lf 1515577)) (node (lf 6510338127) (lf 882795697320525860) (lf 6510338127) (lf 6510338127)) (node (lf 3260681) (lf 140753059315816) (lf 3260681) (lf 3260681))) (node (node (lf 5301723143) (lf 1144026463994478620) (lf 5301723143) (lf 5301723143)) (node (lf 1548473) (lf 1144030865262624852) (lf 1548473) (lf 1548473)) (node (lf 16040927463) (lf 1130534361642156102) (lf 16040927463) (lf 16040927463)) (lf 3408207)) (node (node (lf 10551960982613777399830) (lf 1116992771199516702) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 936859236700815496) (lf 1144030862041055310) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 893033) (lf 1153030365385375752) (lf 893033) (lf 893033)) (lf 11677491228)) (node (node (lf 11745452171) (lf 954873083440300104) (lf 11745452171) (lf 11745452171)) (node (lf 134704470204565) (lf 1130512367516958732) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528305946681) (lf 1153022670682914852) (lf 66528305946681) (lf 66528305946681)) (lf 116559776604244))) (node (node (node (lf 1543626759) (lf 11274928156) (lf 1543626759) (lf 1543626759)) (node (lf 1515701) (lf 117659287683158) (lf 1515701) (lf 1515701)) (node (lf 843877) (lf 1130511269750145062) (lf 843877) (lf 843877)) (lf 3408159)) (node (node (lf 12013723795) (lf 139646433230876) (lf 12013723795) (lf 12013723795)) (node (lf 97926090784102505085681668) (lf 9371864822732938641460) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 136904835899593) (lf 17181573243) (lf 136904835899593) (lf 136904835899593)) (lf 3375457)) (node (node (lf 99517413531813) (lf 1117009263874179102) (lf 99517413531813) (lf 99517413531813)) (node (lf 130306155323595) (lf 9372081014206750490710) (lf 130306155323595) (lf 130306155323595)) (node (lf 112434676557187076642734132) (lf 936838891842076684) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 138551552344092)) (node (node (lf 1071952929991475342) (lf 1117009267095699540) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 999917328870719638) (lf 747682759824424974) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056315) (lf 1153029267886997542) (lf 2056315) (lf 2056315)) (lf 13087653984))) (node (node (node (lf 7305658333200028598407) (lf 139649520484380) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1548443) (lf 98967724228660) (lf 1548443) (lf 1548443)) (node (lf 1925283) (lf 138002669436984) (lf 1925283) (lf 1925283)) (lf 3375413)) (node (node (lf 1237015) (lf 98967589650462) (lf 1237015) (lf 1237015)) (node (lf 98531217821732469624815622) (lf 7896125297933001785398) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941613) (lf 140754334580840) (lf 1941613) (lf 1941613)) (lf 3482023)) (node (node (lf 10847144912192639614982) (lf 109962706878536) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8707854107422429315212) (lf 1130494775062216712) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 134705544077493) (lf 936838891976294414) (lf 134705544077493) (lf 134705544077493)) (lf 138546787147806)) (node (node (lf 64325255864357) (lf 116559910895700) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827037) (lf 1130485979774369812) (lf 1827037) (lf 1827037)) (node (lf 9445872513900345131196) (lf 140749837107256) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 1117002671837872200))))) (node (node (node (node (node (lf 155653) (lf 112161125564492) (lf 155653) (lf 155653)) (node (lf 93091568025198314593337364) (lf 139649655079038) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1827027) (lf 882790749048438804) (lf 1827027) (lf 1827027)) (node (lf 1720444884832075838) (lf 8560181070686570725444) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 11342520453) (lf 116559910174748) (lf 11342520453) (lf 11342520453)) (node (lf 2056383) (lf 918834391219273782) (lf 2056383) (lf 2056383)) (node (lf 7315726437) (lf 1130534360702631992) (lf 7315726437) (lf 7315726437)) (lf 3424567)) (node (node (lf 10256777044238822162438) (lf 116559775957022) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1035937878814244998) (lf 100062001217590) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 139104127639725) (lf 1099009161364930670) (lf 139104127639725) (lf 139104127639725)) (lf 3449251)) (node (node (lf 127005875314855) (lf 136350985945208) (lf 127005875314855) (lf 127005875314855)) (node (lf 12322848423038629232654) (lf 891797947497889800) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 9298262528114529304756) (lf 1153029266276384782) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 13087637672))) (node (node (node (lf 7158066364012550996100) (lf 116561319559252) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339772698647) (lf 1116992774689718326) (lf 31339772698647) (lf 31339772698647)) (node (lf 8389369941) (lf 1130504671606538262) (lf 8389369941) (lf 8389369941)) (node (lf 3293443) (lf 1044943972181147718) (lf 3293443) (lf 3293443))) (node (node (lf 112711552835723) (lf 1116992771199516700) (lf 112711552835723) (lf 112711552835723)) (node (lf 16980091053) (lf 1135019267961356364) (lf 16980091053) (lf 16980091053)) (node (lf 15906676901) (lf 140750642700356) (lf 15906676901) (lf 15906676901)) (lf 3211591)) (node (node (lf 1515657) (lf 900818886352863262) (lf 1515657) (lf 1515657)) (node (lf 114912455614661) (lf 9371900864724097204300) (lf 114912455614661) (lf 114912455614661)) (node (lf 140203773485231) (lf 1153012773199069192) (lf 140203773485231) (lf 140203773485231)) (lf 3539327)) (node (node (lf 828755251310133384) (lf 954862088324022324) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 64327135158293) (lf 698136016963354636) (lf 64327135158293) (lf 64327135158293)) (node (lf 17114521783) (lf 1153022669743390742) (lf 17114521783) (lf 17114521783)) (lf 98967589650467))) (node (node (node (lf 10000375941) (lf 5234737180) (lf 10000375941) (lf 10000375941)) (node (lf 171531867463732) (lf 116559775957070) (lf 171531867463732) (lf 171531867463732)) (node (lf 6376054815) (lf 138002669273124) (lf 6376054815) (lf 6376054815)) (node (lf 3277077) (lf 140753863868504) (lf 3277077) (lf 3277077))) (node (node (lf 95667109314694) (lf 139646433083420) (lf 95667109314694) (lf 95667109314694)) (node (lf 565315) (lf 136351119769696) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 140754334302278) (lf 16040911047) (lf 16040911047)) (lf 3359063)) (node (node (lf 417827) (lf 963882476215304222) (lf 417827) (lf 417827)) (node (lf 5302231115) (lf 9298122900026426048596) (lf 5302231115) (lf 5302231115)) (node (lf 1990835) (lf 1044909887320686600) (lf 1990835) (lf 1990835)) (lf 5235040284)) (node (node (lf 130303739076749) (lf 1144024267790205000) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002017000365523092) (lf 1130531059214909452) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249018101) (lf 114360215863332) (lf 17249018101) (lf 17249018101)) (lf 13087637600))) (node (node (node (lf 4765048839) (lf 139649252048924) (lf 4765048839) (lf 4765048839)) (node (lf 16711622825) (lf 138550008840288) (lf 16711622825) (lf 16711622825)) (node (lf 1892581) (lf 137999850078246) (lf 1892581) (lf 1892581)) (lf 3178789)) (node (node (lf 46731190509587) (lf 11678318622) (lf 46731190509587) (lf 46731190509587)) (node (lf 125908377247941) (lf 963869282746941492) (lf 125908377247941) (lf 125908377247941)) (node (lf 1117020816129425576) (lf 138004547862616) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3514795)) (node (node (lf 125905424130181) (lf 1135024762163740702) (lf 125905424130181) (lf 125905424130181)) (node (lf 130306155323589) (lf 137998775836694) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104664576181) (lf 936856484028383244) (lf 139104664576181) (lf 139104664576181)) (lf 13087653918)) (node (node (lf 3691421747) (lf 136350717116512) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769431) (lf 891797947900542990) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056435) (lf 1153051258119880742) (lf 2056435) (lf 2056435)) (lf 900827139937992756)))) (node (node (node (node (lf 1138821) (lf 116553870327875) (lf 1138821) (lf 1138821)) (node (lf 134702322573461) (lf 98967589863476) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728715) (lf 114359612375060) (lf 1728715) (lf 1728715)) (node (lf 141304358887647) (lf 1071971073677705284) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1138699) (lf 138550143057948) (lf 1138699) (lf 1138699)) (node (lf 1400987) (lf 1116992774823936054) (lf 1400987) (lf 1400987)) (node (lf 7852630117) (lf 114362363895876) (lf 7852630117) (lf 7852630117)) (lf 3309881)) (node (node (lf 14429642887) (lf 138550008840222) (lf 14429642887) (lf 14429642887)) (node (lf 48933166964805) (lf 9298113876334496874550) (lf 48933166964805) (lf 48933166964805)) (node (lf 130307497500845) (lf 140753864188020) (lf 130307497500845) (lf 130307497500845)) (lf 3375485)) (node (node (lf 8486285992611741450374) (lf 100067236446262) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027423944) (lf 85221278679048) (lf 14027423944) (lf 14027423944)) (node (lf 16712097975) (lf 140751448162318) (lf 16712097975) (lf 16712097975)) (lf 109964250382408))) (node (node (node (lf 2483101701) (lf 136352529055840) (lf 2483101701) (lf 2483101701)) (node (lf 12416639143) (lf 109962706141256) (lf 12416639143) (lf 12416639143)) (node (lf 8389369885) (lf 137998776336406) (lf 8389369885) (lf 8389369885)) (node (lf 3416479) (lf 127557308317784) (lf 3416479) (lf 3416479))) (node (node (lf 918828891447050372) (lf 1117002666804314140) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8523341855) (lf 11677728846) (lf 8523341855) (lf 8523341855)) (node (lf 1892455) (lf 108862053744710) (lf 1892455) (lf 1892455)) (lf 3457353)) (node (node (lf 1269907) (lf 98962489376798) (lf 1269907) (lf 1269907)) (node (lf 114912455614601) (lf 1117004865827766348) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407344877742) (lf 936856483759947784) (lf 131407344877742) (lf 131407344877742)) (lf 13086474268)) (node (node (lf 1044936279962468488) (lf 100066833055798) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 64327135043605) (lf 738675560435449868) (lf 64327135043605) (lf 64327135043605)) (node (lf 1144050661036048566) (lf 114359276339222) (lf 1144050661036048566) (lf 1144050661036048566)) (lf 109964250415176))) (node (node (node (lf 13221666949) (lf 136347495153692) (lf 13221666949) (lf 13221666949)) (node (lf 136901614297269) (lf 138550008840270) (lf 136901614297269) (lf 136901614297269)) (node (lf 17114587351) (lf 1130531060825522212) (lf 17114587351) (lf 17114587351)) (lf 3375389)) (node (node (lf 1006739465) (lf 1144030862041055260) (lf 1006739465) (lf 1006739465)) (node (lf 1614019) (lf 1144050656471924856) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 138004280246376) (lf 15503777959) (lf 15503777959)) (lf 3277145)) (node (node (lf 1466531) (lf 1144026463994478622) (lf 1466531) (lf 1466531)) (node (lf 1679437) (lf 9298276022413756923988) (lf 1679437) (lf 1679437)) (node (lf 68727329415221) (lf 1153055654153191432) (lf 68727329415221) (lf 68727329415221)) (lf 117653516083228)) (node (node (lf 1062952877763674252) (lf 1135019267558703180) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 52232775721031) (lf 1098963530625744908) (lf 52232775721031) (lf 52232775721031)) (node (lf 17249018041) (lf 1098992669294493732) (lf 17249018041) (lf 17249018041)) (lf 138551552737404))) (node (node (node (lf 13355786375) (lf 112161729380380) (lf 13355786375) (lf 13355786375)) (node (lf 1007677) (lf 1144052855360962684) (lf 1007677) (lf 1007677)) (node (lf 1876131) (lf 1130534359494672422) (lf 1876131) (lf 1876131)) (lf 3326245)) (node (node (lf 10182981059645083369476) (lf 116559507521566) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8412634141899923931268) (lf 1144013269855109172) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1117020815994978472) (lf 17180876888) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3178857)) (node (node (lf 8412490009117514285188) (lf 139646433230878) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 130306155323533) (lf 698139315229851656) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104933028021) (lf 140751448145932) (lf 139104933028021) (lf 139104933028021)) (lf 5235040286)) (node (node (lf 12282388627) (lf 1144050656069271672) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769417) (lf 1044920335231418382) (lf 66526963769417) (lf 66526963769417)) (node (lf 14020088513050675347516) (lf 1153030368606601272) (lf 14020088513050675347516) (lf 14020088513050675347516)) (lf 1144013269854871604)))) (node (node (node (node (lf 1138823) (lf 13087014990) (lf 1138823) (lf 1138823)) (node (lf 134702322458773) (lf 1116991675178090548) (lf 134702322458773) (lf 134702322458773)) (node (lf 1663131) (lf 1130531059751780372) (lf 1663131) (lf 1663131)) (node (lf 17249067257) (lf 1071964470836396100) (lf 17249067257) (lf 17249067257))) (node (node (lf 13624254603) (lf 954862082686615580) (lf 13624254603) (lf 13624254603)) (node (lf 4094074909) (lf 109962840358984) (lf 4094074909) (lf 4094074909)) (node (lf 7852564517) (lf 1044942876092203076) (lf 7852564517) (lf 7852564517)) (lf 3350935)) (node (node (lf 10134659209) (lf 112161863598110) (lf 10134659209) (lf 10134659209)) (node (lf 48933166964745) (lf 1135007169977778230) (lf 48933166964745) (lf 48933166964745)) (node (lf 1067481769849749676) (lf 1152998479547695112) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3506557)) (node (node (lf 92919941079177) (lf 117659422490710) (lf 92919941079177) (lf 92919941079177)) (node (lf 5839167571) (lf 1062934733338279944) (lf 5839167571) (lf 5839167571)) (node (lf 16711999703) (lf 936856484565254164) (lf 16711999703) (lf 16711999703)) (lf 117660831776854))) (node (node (node (lf 4630618117) (lf 139651063988320) (lf 4630618117) (lf 4630618117)) (node (lf 12819292327) (lf 1144024268058640456) (lf 12819292327) (lf 12819292327)) (node (lf 138553297895628) (lf 1130537656955863062) (lf 138553297895628) (lf 138553297895628)) (node (lf 3383707) (lf 1062977069367787624) (lf 3383707) (lf 3383707))) (node (node (lf 1171471) (lf 963882476215304220) (lf 1171471) (lf 1171471)) (node (lf 12819292335) (lf 116559910273108) (lf 12819292335) (lf 12819292335)) (node (lf 7449927751) (lf 1062958374113345606) (lf 7449927751) (lf 7449927751)) (lf 3457357)) (node (node (lf 10478164998020038606868) (lf 918834384642424862) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 128106595131529) (lf 9372062994310682837068) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449976937) (lf 936857583271591944) (lf 7449976937) (lf 7449976937)) (lf 11543273500)) (node (node (lf 11745468587) (lf 1135007172930797622) (lf 11745468587) (lf 11745468587)) (node (lf 117112149942421) (lf 882790748511567884) (lf 117112149942421) (lf 117112149942421)) (node (lf 2039929) (lf 936839992964333604) (lf 2039929) (lf 2039929)) (lf 11544059982))) (node (node (node (lf 1543577607) (lf 98967321215004) (lf 1543577607) (lf 1543577607)) (node (lf 12416639145) (lf 1117009267364134996) (lf 12416639145) (lf 12416639145)) (node (lf 193520556818524) (lf 1130537657895387172) (lf 193520556818524) (lf 193520556818524)) (lf 3490077)) (node (node (lf 149534520999944) (lf 1144031961552699420) (lf 149534520999944) (lf 149534520999944)) (node (lf 1613893) (lf 9297978767246163886132) (lf 1613893) (lf 1613893)) (node (lf 136904835915977) (lf 138004682899566) (lf 136904835915977) (lf 136904835915977)) (lf 3440987)) (node (node (lf 1315106069256880132) (lf 136347495546910) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12249052438445024641036) (lf 1135024762163822678) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 68727329169461) (lf 936830095748923404) (lf 68727329169461) (lf 68727329169461)) (lf 136347495456796)) (node (node (lf 131403384938639) (lf 138549740404814) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134471) (lf 698140415144149006) (lf 14430134471) (lf 14430134471)) (node (lf 136905641238713) (lf 1153022670817132582) (lf 136905641238713) (lf 136905641238713)) (lf 13087653966))) (node (node (node (lf 11208417415) (lf 11543511068) (lf 11208417415) (lf 11208417415)) (node (lf 1564861) (lf 98967724081204) (lf 1564861) (lf 1564861)) (node (lf 1892515) (lf 1130511270958104632) (lf 1892515) (lf 1892515)) (lf 3309863)) (node (node (lf 14295408773) (lf 138549740404766) (lf 14295408773) (lf 14295408773)) (node (lf 47834058006599) (lf 900819987475267638) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906726059) (lf 1071984265065775208) (lf 15906726059) (lf 15906726059)) (lf 3342697)) (node (node (lf 1324087979878400006) (lf 11678351528) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 8117504253868195217548) (lf 738675560167014408) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104664461525) (lf 936830095883141134) (lf 139104664461525) (lf 139104664461525)) (lf 10939531294)) (node (node (lf 1482805) (lf 109962841129032) (lf 1482805) (lf 1482805)) (node (lf 761931) (lf 1130534357884059662) (lf 761931) (lf 761931)) (node (lf 141304224719085) (lf 1071971072872398904) (lf 141304224719085) (lf 141304224719085)) (lf 963880282359513160)))) (node (node (node (node (lf 1204363) (lf 138551552344142) (lf 1204363) (lf 1204363)) (node (lf 9002839869819446395028) (lf 918834391085056054) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510321741) (lf 140747421474836) (lf 6510321741) (lf 6510321741)) (node (lf 3195139) (lf 1153055658179723332) (lf 3195139) (lf 3195139))) (node (node (lf 1155085) (lf 1135006070465789980) (lf 1155085) (lf 1155085)) (node (lf 1548461) (lf 112161863614540) (lf 1548461) (lf 1548461)) (node (lf 15638241477) (lf 1071964473856475204) (lf 15638241477) (lf 15638241477)) (lf 3260741)) (node (node (lf 12416376969) (lf 11677728798) (lf 12416376969) (lf 12416376969)) (node (lf 57729259970569) (lf 1135017065582428232) (lf 57729259970569) (lf 57729259970569)) (node (lf 1957999) (lf 1153002877594271752) (lf 1957999) (lf 1957999)) (lf 3408255)) (node (node (lf 101716168319113) (lf 139649655046270) (lf 101716168319113) (lf 101716168319113)) (node (lf 16309215443) (lf 1098963530357309448) (lf 16309215443) (lf 16309215443)) (node (lf 17114751159) (lf 140751448211476) (lf 17114751159) (lf 17114751159)) (lf 138551552704636))) (node (node (node (lf 9463472261) (lf 11677188124) (lf 9463472261) (lf 9463472261)) (node (lf 66524279136309) (lf 112161729544268) (lf 66524279136309) (lf 66524279136309)) (node (lf 8523620447) (lf 1130511269615927332) (lf 8523620447) (lf 8523620447)) (node (lf 3293449) (lf 1071986467645800556) (lf 3293449) (lf 3293449))) (node (node (lf 5301854223) (lf 117653516173340) (lf 5301854223) (lf 5301854223)) (node (lf 2105533) (lf 117659421900886) (lf 2105533) (lf 2105533)) (node (lf 1908967) (lf 1098987171132375110) (lf 1908967) (lf 1908967)) (lf 3457359)) (node (node (lf 10551960982613777399822) (lf 1135007169977434142) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1044945627757707400) (lf 136347495694414) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 202317522370664) (lf 114358336815112) (lf 202317522370664) (lf 202317522370664)) (lf 13087653916)) (node (node (lf 15772016811) (lf 963880282695057480) (lf 15772016811) (lf 15772016811)) (node (lf 1098999269653364932) (lf 114359612309516) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 66527500640313) (lf 936856485638996004) (lf 66527500640313) (lf 66527500640313)) (lf 116559775957059))) (node (node (node (lf 2617368583) (lf 117659019165724) (lf 2617368583) (lf 2617368583)) (node (lf 16711622837) (lf 1117010366875762774) (lf 16711622837) (lf 16711622837)) (node (lf 942181) (lf 891803996086911014) (lf 942181) (lf 942181)) (lf 3440927)) (node (node (lf 14161436819) (lf 1135043453861691420) (lf 14161436819) (lf 14161436819)) (node (lf 97926681079912863791333380) (lf 98962489589812) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136904835899561) (lf 17181925584) (lf 136904835899561) (lf 136904835899561)) (lf 3408225)) (node (node (lf 95119098552453) (lf 1135023662652096542) (lf 95119098552453) (lf 95119098552453)) (node (lf 114912724082829) (lf 1135043453861691488) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104933028083) (lf 1153011673955860492) (lf 139104933028083) (lf 139104933028083)) (lf 139646432993308)) (node (node (lf 1071961176664260750) (lf 1135023665605214292) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53332287348821) (lf 1130494775464869902) (lf 53332287348821) (lf 53332287348821)) (node (lf 1024123) (lf 1153030367398641702) (lf 1024123) (lf 1024123)) (lf 136352529498232))) (node (node (node (lf 1122313) (lf 98967723868188) (lf 1122313) (lf 1122313)) (node (lf 2056381) (lf 1116991675312308276) (lf 2056381) (lf 2056381)) (node (lf 1990851) (lf 138001058037816) (lf 1990851) (lf 1990851)) (lf 3391797)) (node (node (lf 30238650327059) (lf 100067101294622) (lf 30238650327059) (lf 30238650327059)) (node (lf 127008023060679) (lf 918834385984782390) (lf 127008023060679) (lf 127008023060679)) (node (lf 8389501035) (lf 1071986464089030764) (lf 8389501035) (lf 8389501035)) (lf 3195253)) (node (node (lf 100617059377319) (lf 112161730134092) (lf 100617059377319) (lf 100617059377319)) (node (lf 8707854109071898083468) (lf 828747552714588168) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298276040563618513108) (lf 936839991487938574) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 138551552344094)) (node (node (lf 64325255864341) (lf 117659422523478) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810643) (lf 738675560972320788) (lf 1810643) (lf 1810643)) (node (lf 9445872513900345000124) (lf 1153051259327840312) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 1135017070347386952))))) (node (node (node (node (node (lf 548871) (lf 112163273048140) (lf 548871) (lf 548871)) (node (lf 93091568025196665124454420) (lf 819754099771097140) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1827019) (lf 1130511268542185492) (lf 1827019) (lf 1827019)) (node (lf 1720444884831944766) (lf 1153030369411907652) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 13490004101) (lf 117659421818908) (lf 13490004101) (lf 13490004101)) (node (lf 1466539) (lf 954863188238303286) (lf 1466539) (lf 1466539)) (node (lf 7852597349) (lf 1130537659237564472) (lf 7852597349) (lf 7852597349)) (lf 3178809)) (node (node (lf 12282159251) (lf 117659287601182) (lf 12282159251) (lf 12282159251)) (node (lf 8486466154191170060422) (lf 1135007169977630774) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 130307900154029) (lf 1130537662861443182) (lf 130307900154029) (lf 130307900154029)) (lf 3506553)) (node (node (lf 100617059360903) (lf 138550009200764) (lf 100617059360903) (lf 100617059360903)) (node (lf 12322920488879339945998) (lf 1130512367248523272) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 9298276040562678857908) (lf 114358739468302) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 11678318755))) (node (node (node (lf 1089541) (lf 117660831187030) (lf 1089541) (lf 1089541)) (node (lf 11437260579666835947558) (lf 1135007173199233078) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 6241820701) (lf 1130511268676403222) (lf 6241820701) (lf 6241820701)) (node (lf 3318163) (lf 140750776631366) (lf 3318163) (lf 3318163))) (node (node (lf 112711552835717) (lf 1135007169977434140) (lf 112711552835717) (lf 112711552835717)) (node (lf 1564735) (lf 1144026467216113740) (lf 1564735) (lf 1564735)) (node (lf 16443547845) (lf 140754334285892) (lf 16443547845) (lf 16443547845)) (lf 3260743)) (node (node (lf 101165137297544) (lf 918833285130780702) (lf 101165137297544) (lf 101165137297544)) (node (lf 128106595147973) (lf 963882476886474828) (lf 128106595147973) (lf 128106595147973)) (node (lf 140203773452463) (lf 936849886690082824) (lf 140203773452463) (lf 140203773452463)) (lf 13086867491)) (node (node (lf 1044936279962468516) (lf 963869287578779700) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 64327403610181) (lf 698139315498287116) (lf 64327403610181) (lf 64327403610181)) (node (lf 15503909047) (lf 936856484699471894) (lf 15503909047) (lf 15503909047)) (lf 98967590559796))) (node (node (node (lf 11074117765) (lf 116553869934620) (lf 11074117765) (lf 11074117765)) (node (lf 12416639157) (lf 117659287601230) (lf 12416639157) (lf 12416639157)) (node (lf 8523604047) (lf 90170356072484) (lf 8523604047) (lf 8523604047)) (node (lf 3162391) (lf 1153055660864077932) (lf 3162391) (lf 3162391))) (node (node (lf 11678113930) (lf 116554675683356) (lf 11678113930) (lf 11678113930)) (node (lf 581699) (lf 138550143058016) (lf 581699) (lf 581699)) (node (lf 16040911015) (lf 13959913560) (lf 16040911015) (lf 16040911015)) (lf 3424599)) (node (node (lf 1351843) (lf 112156629106718) (lf 1351843) (lf 1351843)) (node (lf 99740291179273090748661770) (lf 9371909876321398472788) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16309182643) (lf 140746615881736) (lf 16309182643) (lf 16309182643)) (lf 13086867484)) (node (node (lf 846771849111306380) (lf 963882481718313036) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1098999269653250196) (lf 1062934733606715404) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16712114409) (lf 1044949473765949476) (lf 16712114409) (lf 16712114409)) (lf 136350985904248))) (node (node (node (lf 9597689991) (lf 11678351388) (lf 9597689991) (lf 9597689991)) (node (lf 2039993) (lf 139649520484448) (lf 2039993) (lf 2039993)) (node (lf 1925349) (lf 1130531060959739942) (lf 1925349) (lf 1925349)) (lf 3195173)) (node (node (lf 29139004465157) (lf 100066832859166) (lf 29139004465157) (lf 29139004465157)) (node (lf 117111747289221) (lf 9298122882434240004148) (lf 117111747289221) (lf 117111747289221)) (node (lf 1049465172316979368) (lf 130852286480472) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3539297)) (node (node (lf 99517413499013) (lf 1144031961552699422) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912724033677) (lf 16845045787) (lf 114912724033677) (lf 114912724033677)) (node (lf 134706483601589) (lf 1153030365653811212) (lf 134706483601589) (lf 134706483601589)) (lf 109964249595934)) (node (node (lf 12282405043) (lf 138549740404832) (lf 12282405043) (lf 12282405043)) (node (lf 66526426882121) (lf 1130512367651176462) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056427) (lf 1153055656166457382) (lf 2056427) (lf 2056427)) (lf 107214463942708)))) (node (node (node (node (lf 1204357) (lf 116561319460942) (lf 1204357) (lf 1204357)) (node (lf 101716973625493) (lf 954862088592457780) (lf 101716973625493) (lf 101716973625493)) (node (lf 2056403) (lf 138002669142036) (lf 2056403) (lf 2056403)) (node (lf 9445881521099197104318) (lf 1098992671441977412) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1006739467) (lf 139649654702108) (lf 1006739467) (lf 1006739467)) (node (lf 2056363) (lf 1135007173333450806) (lf 2056363) (lf 2056363)) (node (lf 7315693637) (lf 138002669535300) (lf 7315693637) (lf 7315693637)) (lf 3359035)) (node (node (lf 14429905047) (lf 139649520484382) (lf 14429905047) (lf 14429905047)) (node (lf 57729259987013) (lf 963870382258569270) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104127393965) (lf 140754334679156) (lf 139104127393965) (lf 139104127393965)) (lf 3391869)) (node (node (lf 8486322021408760414342) (lf 109962841096264) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1712332) (lf 137997836812296) (lf 1712332) (lf 1712332)) (node (lf 17114800359) (lf 140747018534926) (lf 17114800359) (lf 17114800359)) (lf 112163273637964))) (node (node (node (lf 4630585349) (lf 138549404860512) (lf 4630585349) (lf 4630585349)) (node (lf 12416639127) (lf 954873083708735560) (lf 12416639127) (lf 12416639127)) (node (lf 14832804045) (lf 1130531059885998102) (lf 14832804045) (lf 14832804045)) (node (lf 3449251) (lf 130855843250264) (lf 3449251) (lf 3449251))) (node (node (lf 112161729912970) (lf 1135017065582231580) (lf 112161729912970) (lf 112161729912970)) (node (lf 1564855) (lf 136351119769678) (lf 1564855) (lf 1564855)) (node (lf 7449944167) (lf 138001997561926) (lf 7449944167) (lf 7449944167)) (lf 3293515)) (node (node (lf 1269899) (lf 1116991671687872542) (lf 1269899) (lf 1269899)) (node (lf 128106595147913) (lf 1135019264605683788) (lf 128106595147913) (lf 128106595147913)) (node (lf 139654017663150) (lf 882780299661443080) (lf 139654017663150) (lf 139654017663150)) (lf 11275624476)) (node (node (lf 1044936279962452104) (lf 963870387090407478) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 102762974726248130400632900) (lf 747682759690207244) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1117025763931635894) (lf 140751448227862) (lf 1117025763931635894) (lf 1117025763931635894)) (lf 112161729380387))) (node (node (node (lf 13221798021) (lf 138546786844700) (lf 13221798021) (lf 13221798021)) (node (lf 12416639145) (lf 139649520484430) (lf 12416639145) (lf 12416639145)) (node (lf 1585320401457348696) (lf 1062939682415673380) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3391773)) (node (node (lf 122893) (lf 117654187327516) (lf 122893) (lf 122893)) (node (lf 1630403) (lf 1144052855495180412) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 129756331991148) (lf 1908841) (lf 1908841)) (lf 3342681)) (node (node (lf 1351717) (lf 116553870327838) (lf 1351717) (lf 1351717)) (node (lf 59928551710733) (lf 9372062998708729348180) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727597867093) (lf 936826797213990924) (lf 68727597867093) (lf 68727597867093)) (lf 117660831105052)) (node (node (lf 8707709974640019669132) (lf 1144026466813460556) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48934106488855) (lf 1130537656284774412) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712016057) (lf 140751448342564) (lf 16712016057) (lf 16712016057)) (lf 139649520484387))) (node (node (node (lf 10134610055) (lf 11543363612) (lf 10134610055) (lf 10134610055)) (node (lf 516147) (lf 819754099905314868) (lf 516147) (lf 516147)) (node (lf 1925351) (lf 1130537658029604902) (lf 1925351) (lf 1925351)) (lf 3162407)) (node (node (lf 12147925139) (lf 117659019165726) (lf 12147925139) (lf 12147925139)) (node (lf 8412670170696942895236) (lf 9298276004821570879540) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315742795) (lf 17181925464) (lf 7315742795) (lf 7315742795)) (lf 3211625)) (node (node (lf 8412526037914533249156) (lf 1135043453861691422) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 130306960629957) (lf 1130484879457419272) (lf 130306960629957) (lf 130306960629957)) (node (lf 136905641205973) (lf 1071933684510818316) (lf 136905641205973) (lf 136905641205973)) (lf 13086867486)) (node (node (lf 16308953267) (lf 1144052855092527228) (lf 16308953267) (lf 16308953267)) (node (lf 12691900403601495457864) (lf 1130531059349127182) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 14020088513050675216444) (lf 114361558040632) (lf 14020088513050675216444) (lf 14020088513050675216444)) (lf 900827140072210486)))) (node (node (node (node (lf 1204359) (lf 136347495546947) (lf 1204359) (lf 1204359)) (node (lf 6936804533563976614036) (lf 1135006073687605300) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9224371956932425629850) (lf 1062934734143586324) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17249050873) (lf 140750642413636) (lf 17249050873) (lf 17249050873))) (node (node (lf 11476787339) (lf 963869282075574300) (lf 11476787339) (lf 11476787339)) (node (lf 8389107765) (lf 954873083842953288) (lf 8389107765) (lf 8389107765)) (node (lf 6778560549) (lf 1130531062973005892) (lf 6778560549) (lf 6778560549)) (lf 3547567)) (node (node (lf 12416376981) (lf 11677581342) (lf 12416376981) (lf 12416376981)) (node (lf 57729259986953) (lf 1144014369366736950) (lf 57729259986953) (lf 57729259986953)) (node (lf 1135037413930401964) (lf 936826796945555464) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3539325)) (node (node (lf 128104447402149) (lf 11678318688) (lf 128104447402149) (lf 128104447402149)) (node (lf 14430150867) (lf 1130533257969762312) (lf 14430150867) (lf 14430150867)) (node (lf 16711999671) (lf 1153029266679037972) (lf 16711999671) (lf 16711999671)) (lf 11275624544))) (node (node (node (lf 2483200005) (lf 1144050653250650179) (lf 2483200005) (lf 2483200005)) (node (lf 12282290327) (lf 112161729396812) (lf 12282290327) (lf 12282290327)) (node (lf 1826911) (lf 140754333909014) (lf 1826911) (lf 1826911)) (node (lf 3178761) (lf 1071984268622545000) (lf 3178761) (lf 3178761))) (node (node (lf 2080497675) (lf 1117004865827602460) (lf 2080497675) (lf 2080497675)) (node (lf 17114325167) (lf 1117009267498352724) (lf 17114325167) (lf 17114325167)) (node (lf 7449927719) (lf 1130533262130511942) (lf 7449927719) (lf 7449927719)) (lf 3490125)) (node (node (lf 10478164998020038606860) (lf 963870381587218462) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 128107132035209) (lf 9372081008709192351820) (lf 128107132035209) (lf 128107132035209)) (node (lf 909421) (lf 891787498916200456) (lf 909421) (lf 909421)) (lf 13087637532)) (node (node (lf 11611234443) (lf 1144014372185554998) (lf 11611234443) (lf 11611234443)) (node (lf 134705007206597) (lf 1130511268005314572) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528306077785) (lf 1153012775078117412) (lf 66528306077785) (lf 66528306077785)) (lf 13087637582))) (node (node (node (lf 2617319431) (lf 109962437656604) (lf 2617319431) (lf 2617319431)) (node (lf 136901614297257) (lf 1135023665873649748) (lf 136901614297257) (lf 136901614297257)) (node (lf 193520556818520) (lf 140754334023716) (lf 193520556818520) (lf 193520556818520)) (lf 3522845)) (node (node (lf 1543675923) (lf 136347495694364) (lf 1543675923) (lf 1543675923)) (node (lf 46734412161093) (lf 9371765743541136310324) (lf 46734412161093) (lf 46734412161093)) (node (lf 136904835915945) (lf 138005085552756) (lf 136904835915945) (lf 136904835915945)) (lf 3473755)) (node (node (lf 10773348927598900822020) (lf 139646433083422) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12249124504285601153036) (lf 1144031961552781398) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 112434676557187077582258228) (lf 936831195260567564) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (lf 136352529055772)) (node (node (lf 855780147877691534) (lf 139649252048974) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14967038151) (lf 1130485979371716622) (lf 14967038151) (lf 14967038151)) (node (lf 141303956185273) (lf 936856485773213734) (lf 141303956185273) (lf 141303956185273)) (lf 116561320198228))) (node (node (node (lf 13355901063) (lf 136350985551900) (lf 13355901063) (lf 13355901063)) (node (lf 1548467) (lf 954862088726675508) (lf 1548467) (lf 1548467)) (node (lf 1990891) (lf 1130512370469748792) (lf 1990891) (lf 1990891)) (lf 3326247)) (node (node (lf 14295670933) (lf 139649252048926) (lf 14295670933) (lf 14295670933)) (node (lf 56630151012359) (lf 9150485880549023481910) (lf 56630151012359) (lf 56630151012359)) (node (lf 16040943819) (lf 1130534363923857512) (lf 16040943819) (lf 16040943819)) (lf 3285391)) (node (node (lf 1324114369164140578) (lf 98967590600756) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 8707800064226900869260) (lf 1130493675550572552) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104664461493) (lf 936831195394785294) (lf 139104664461493) (lf 139104664461493)) (lf 13087014942)) (node (node (lf 64324987412501) (lf 112161864384588) (lf 64324987412501) (lf 64324987412501)) (node (lf 778315) (lf 140747891392526) (lf 778315) (lf 778315)) (node (lf 139104664527069) (lf 1098992670636671032) (lf 139104664527069) (lf 139104664527069)) (lf 963880284506996808)))) (node (node (node (node (lf 1335435) (lf 139646433083459) (lf 1335435) (lf 1335435)) (node (lf 9002857884217955877012) (lf 954863188104085558) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8389402717) (lf 140754333892628) (lf 8389402717) (lf 8389402717)) (node (lf 3219847) (lf 114362497564742) (lf 3219847) (lf 3219847))) (node (node (lf 1946263563) (lf 1144013269854748700) (lf 1946263563) (lf 1946263563)) (node (lf 2072765) (lf 954875282866208844) (lf 2072765) (lf 2072765)) (node (lf 15638241445) (lf 1130534361507938372) (lf 15638241445) (lf 15638241445)) (lf 3293509)) (node (node (lf 1220745) (lf 136351119769630) (lf 1220745) (lf 1220745)) (node (lf 57730333745161) (lf 9298276015816687157320) (lf 57730333745161) (lf 57730333745161)) (node (lf 8523735143) (lf 1153003977105915912) (lf 8523735143) (lf 8523735143)) (lf 3441023)) (node (node (lf 128105521160357) (lf 819754099502661684) (lf 128105521160357) (lf 128105521160357)) (node (lf 14430134419) (lf 1130537656016338952) (lf 14430134419) (lf 14430134419)) (node (lf 16309215415) (lf 1153055654958497812) (lf 16309215415) (lf 16309215415)) (lf 11678351395))) (node (node (node (lf 10000343173) (lf 98959536406556) (lf 10000343173) (lf 10000343173)) (node (lf 171527639580724) (lf 1117004869317623884) (lf 171527639580724) (lf 171527639580724)) (node (lf 6510338079) (lf 891802896575283236) (lf 6510338079) (lf 6510338079)) (node (lf 3326217) (lf 140753327751276) (lf 3326217) (lf 3326217))) (node (node (lf 43432789794823) (lf 6443089948) (lf 43432789794823) (lf 43432789794823)) (node (lf 2105529) (lf 1117010367009980502) (lf 2105529) (lf 2105529)) (node (lf 15638257863) (lf 1130537660177088582) (lf 15638257863) (lf 15638257863)) (lf 3539279)) (node (node (lf 303139) (lf 1117002666804314142) (lf 303139) (lf 303139)) (node (lf 1044949476249747592) (lf 138546787385422) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 2007283) (lf 1044949471886901256) (lf 2007283) (lf 2007283)) (lf 107214463729692)) (node (node (lf 95119232770189) (lf 109962437853256) (lf 95119232770189) (lf 95119232770189)) (node (lf 990909030104334484) (lf 85221547114508) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1693419988130267224) (lf 1153029267752779812) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 116561320181844))) (node (node (node (lf 4764852231) (lf 11275075612) (lf 4764852231) (lf 4764852231)) (node (lf 12416622761) (lf 1135024765385277526) (lf 12416622761) (lf 12416622761)) (node (lf 827427) (lf 1130512369261789222) (lf 827427) (lf 827427)) (lf 3473695)) (node (node (lf 7748434236364146507923) (lf 1144050653250650140) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97926681115941660810297348) (lf 1144013269854961716) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108474212521) (lf 127553751547992) (lf 128108474212521) (lf 128108474212521)) (lf 3440993)) (node (node (lf 125905692598437) (lf 1144030862041055262) (lf 125905692598437) (lf 125905692598437)) (node (lf 130305886871749) (lf 1144050653250650208) (lf 130305886871749) (lf 130305886871749)) (node (lf 136905641320661) (lf 1153012773467504652) (lf 136905641320661) (lf 136905641320661)) (lf 139651063988252)) (node (node (lf 1071961176664227982) (lf 1144030864859971668) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48934106603593) (lf 828747553117241358) (lf 48934106603593) (lf 48934106603593)) (node (lf 1040507) (lf 114360350081062) (lf 1040507) (lf 1040507)) (lf 138550143377532))) (node (node (node (lf 1188989884648439812) (lf 100067235512348) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1564851) (lf 1135006073821823028) (lf 1564851) (lf 1564851)) (node (lf 1990819) (lf 1130531062167699512) (lf 1990819) (lf 1990819)) (lf 3424565)) (node (node (lf 30238650327047) (lf 109962706092062) (lf 30238650327047) (lf 30238650327047)) (node (lf 118210990497927) (lf 9298077847537477845046) (lf 118210990497927) (lf 118210990497927)) (node (lf 68726792478797) (lf 1130534364192292972) (lf 68726792478797) (lf 68726792478797)) (lf 3277173)) (node (node (lf 96218610196615) (lf 116559776645204) (lf 96218610196615) (lf 96218610196615)) (node (lf 61028197556295) (lf 1130504670667014152) (lf 61028197556295) (lf 61028197556295)) (node (lf 9298276040563618513076) (lf 936849887092736014) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 139646432993310)) (node (node (lf 64324987297813) (lf 11678351456) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810635) (lf 1130493676355878932) (lf 1810635) (lf 1810635)) (node (lf 9445872513899808129212) (lf 1153055657374416952) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 1144024264971190339))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1117004870861127756) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517816152213) (lf 900818893063913524) (lf 99517816152213) (lf 99517816152213)) (node (lf 2056415) (lf 891797948303196180) (lf 2056415) (lf 2056415)) (node (lf 14093884496544365527102) (lf 114362363347012) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 13490266249) (lf 11677728796) (lf 13490266249) (lf 13490266249)) (node (lf 1466523) (lf 963870387493060662) (lf 1466523) (lf 1466523)) (node (lf 7047258181) (lf 891820488761327684) (lf 7047258181) (lf 7047258181)) (lf 3211577)) (node (node (lf 14429642899) (lf 11543511070) (lf 14429642899) (lf 14429642899)) (node (lf 1035945575395639430) (lf 954863183003811894) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104127590605) (lf 140753461534830) (lf 139104127590605) (lf 139104127590605)) (lf 3187075)) (node (node (lf 127005875364007) (lf 139649520828542) (lf 127005875364007) (lf 127005875364007)) (node (lf 12322920488879339913230) (lf 114359612276744) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 17114800371) (lf 1044949472289554446) (lf 17114800371) (lf 17114800371)) (lf 13087654056))) (node (node (node (lf 872488965) (lf 1135024766928781398) (lf 872488965) (lf 872488965)) (node (lf 11437260579666835947542) (lf 1144014372453990454) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 8389369933) (lf 1130512368188047382) (lf 8389369933) (lf 8389369933)) (node (lf 3326211) (lf 1153049061244076102) (lf 3326211) (lf 3326211))) (node (node (lf 94567463469188) (lf 1144014369366392860) (lf 94567463469188) (lf 94567463469188)) (node (lf 4228309023) (lf 116559910174798) (lf 4228309023) (lf 4228309023)) (node (lf 16443547813) (lf 114362498113606) (lf 16443547813) (lf 16443547813)) (lf 3293511)) (node (node (lf 237595) (lf 954862082686615582) (lf 237595) (lf 237595)) (node (lf 110514274869385) (lf 9298122895628379537484) (lf 110514274869385) (lf 110514274869385)) (node (lf 139654017663206) (lf 1153022668803866632) (lf 139654017663206) (lf 139654017663206)) (lf 116561319460899)) (node (node (lf 1044928033423917192) (lf 98967321575476) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 48933972254741) (lf 1130484879725854732) (lf 48933972254741) (lf 48933972254741)) (node (lf 1144050661036179670) (lf 1153029266813255702) (lf 1144050661036179670) (lf 1144050661036179670)) (lf 107214598930486))) (node (node (node (lf 13221601413) (lf 117653515780124) (lf 13221601413) (lf 13221601413)) (node (lf 101717107974313) (lf 11543511118) (lf 101717107974313) (lf 101717107974313)) (node (lf 6375989279) (lf 137999715860516) (lf 6375989279) (lf 6375989279)) (lf 3277079)) (node (node (lf 11678113926) (lf 1117009263874179100) (lf 11678113926) (lf 11678113926)) (node (lf 614467) (lf 139649654702176) (lf 614467) (lf 614467)) (node (lf 1892551) (lf 16846028888) (lf 1892551) (lf 1892551)) (lf 3178841)) (node (node (lf 1368227) (lf 1117004865827602462) (lf 1368227) (lf 1368227)) (node (lf 15772262603) (lf 1135023662652194900) (lf 15772262603) (lf 15772262603)) (node (lf 2007157) (lf 1153051256106614792) (lf 2007157) (lf 2007157)) (lf 116553870237724)) (node (node (lf 1062952877763674276) (lf 112161461108812) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1761367) (lf 1071941932861472780) (lf 1761367) (lf 1761367)) (node (lf 16712114361) (lf 1062963872275464228) (lf 16712114361) (lf 16712114361)) (lf 136352529481848))) (node (node (node (lf 10134560903) (lf 98967589650460) (lf 10134560903) (lf 10134560903)) (node (lf 16711622825) (lf 1135043457082949752) (lf 16711622825) (lf 16711622825)) (node (lf 1990885) (lf 1062940781927301158) (lf 1990885) (lf 1990885)) (lf 3260709)) (node (node (lf 46732801187861) (lf 109962437656606) (lf 46732801187861) (lf 46732801187861)) (node (lf 8412670172896167502018) (lf 9371909858729212428340) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9150634525732254580904) (lf 138004682096728) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3162467)) (node (node (lf 125906229502117) (lf 136347495694366) (lf 125906229502117) (lf 125906229502117)) (node (lf 130306960662733) (lf 698134917183275016) (lf 130306960662733) (lf 130306960662733)) (node (lf 139104933028069) (lf 114358605250572) (lf 139104933028069) (lf 139104933028069)) (lf 112155286855710)) (node (node (lf 12148170899) (lf 139649252048992) (lf 12148170899) (lf 12148170899)) (node (lf 53332287332425) (lf 114359612325902) (lf 53332287332425) (lf 53332287332425)) (node (lf 2072701) (lf 936856486981173304) (lf 2072701) (lf 2072701)) (lf 954870335466537012)))) (node (node (node (node (lf 1335429) (lf 117653516173379) (lf 1335429) (lf 1335429)) (node (lf 134702591025317) (lf 963869287847215156) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728667) (lf 85222083985428) (lf 1728667) (lf 1728667)) (node (lf 141304359002361) (lf 140751448604740) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 5033271307) (lf 819754091852234780) (lf 5033271307) (lf 5033271307)) (node (lf 2056347) (lf 1144014372588208182) (lf 2056347) (lf 2056347)) (node (lf 7315693605) (lf 107762542116932) (lf 7315693605) (lf 7315693605)) (lf 3391803)) (node (node (lf 963870385950048390) (lf 98967723868190) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 40136939708425) (lf 9298122883533751631926) (lf 40136939708425) (lf 40136939708425)) (node (lf 1135037413930598604) (lf 936825697433911304) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3416479)) (node (node (lf 8486322024707295297670) (lf 11678318670) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1712328) (lf 1044920334828765192) (lf 1712328) (lf 1712328)) (node (lf 17114800343) (lf 936838892378947604) (lf 17114800343) (lf 17114800343)) (lf 116559507521571))) (node (node (node (lf 1409392645) (lf 138551552344160) (lf 1409392645) (lf 1409392645)) (node (lf 12282388647) (lf 1117002670294368328) (lf 12282388647) (lf 12282388647)) (node (lf 16980353237) (lf 1062934734277804054) (lf 16980353237) (lf 16980353237)) (node (lf 3482023) (lf 134154378182744) (lf 3482023) (lf 3482023))) (node (node (lf 918828891447050372) (lf 1144024264971190300) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1564847) (lf 138550143057998) (lf 1564847) (lf 1564847)) (node (lf 7047274567) (lf 1044943975603830854) (lf 7047274567) (lf 7047274567)) (lf 3342667)) (node (node (lf 10478020865789331144716) (lf 1135006070465789982) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 128107132035269) (lf 1144026463994642508) (lf 128107132035269) (lf 128107132035269)) (node (lf 139654017630382) (lf 8560172030501967134728) (lf 139654017630382) (lf 139654017630382)) (lf 13087604764)) (node (node (lf 1400875) (lf 100066833203254) (lf 1400875) (lf 1400875)) (node (lf 102762974726248130400632852) (lf 1130494775330652172) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144050660230742198) (lf 140747555405846) (lf 1144050660230742198) (lf 1144050660230742198)) (lf 112161730093132))) (node (node (node (lf 1105927) (lf 139646432690204) (lf 1105927) (lf 1105927)) (node (lf 1515703) (lf 963886880033259604) (lf 1515703) (lf 1515703)) (node (lf 1585320401457348696) (lf 1071946881670430756) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3440925)) (node (node (lf 122889) (lf 1117010363385823260) (lf 122889) (lf 122889)) (node (lf 1663171) (lf 7896026217641687826484) (lf 1663171) (lf 1663171)) (node (lf 8121032777) (lf 138004548681836) (lf 8121032777) (lf 8121032777)) (lf 3359067)) (node (node (lf 1315079680977813508) (lf 117653516173342) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 59928551661581) (lf 9372081013107238862932) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727597867061) (lf 639588118806249484) (lf 68727597867061) (lf 68727597867061)) (lf 6442999836)) (node (node (lf 1062952877763625100) (lf 117659019165774) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12617996333166656897094) (lf 140747891376140) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 141303956283625) (lf 140748494929956) (lf 141303956283625) (lf 141303956283625)) (lf 139651064365182))) (node (node (node (lf 11208351879) (lf 116559775957020) (lf 11208351879) (lf 11208351879)) (node (lf 1007679) (lf 900818893198131252) (lf 1007679) (lf 1007679)) (node (lf 1990887) (lf 140748629696550) (lf 1990887) (lf 1990887)) (lf 3211559)) (node (node (lf 14295408787) (lf 11275075614) (lf 14295408787) (lf 14295408787)) (node (lf 8412670172895966150788) (lf 9372062981116543303732) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040960235) (lf 1062977065811017832) (lf 16040960235) (lf 16040960235)) (lf 3260777)) (node (node (lf 8412526040113556504708) (lf 1144050653250650142) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 130305886822541) (lf 698140414741495816) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905641205941) (lf 140746884317196) (lf 136905641205941) (lf 136905641205941)) (lf 116553870237726)) (node (node (lf 16308920467) (lf 98967724851252) (lf 16308920467) (lf 16308920467)) (node (lf 778333) (lf 1062934733740933134) (lf 778333) (lf 778333)) (node (lf 14020088513050138345532) (lf 1044949475108126776) (lf 14020088513050138345532) (lf 14020088513050138345532)) (lf 1135014320695902262)))) (node (node (node (node (lf 1335431) (lf 136352529055822) (lf 1335431) (lf 1335431)) (node (lf 9002857885867424759972) (lf 1144013272942362676) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810525) (lf 1130533258775068692) (lf 1810525) (lf 1810525)) (node (lf 141304291885304) (lf 1153049061109858372) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 13624270987) (lf 98962489376796) (lf 13624270987) (lf 13624270987)) (node (lf 8389107741) (lf 963880283097710664) (lf 8389107741) (lf 8389107741)) (node (lf 15906709733) (lf 1062957274601717828) (lf 15906709733) (lf 15906709733)) (lf 3178821)) (node (node (lf 1237129) (lf 116559910174750) (lf 1237129) (lf 1237129)) (node (lf 57730333745221) (lf 9298276005921082507318) (lf 57730333745221) (lf 57730333745221)) (node (lf 9298226494919463764140) (lf 639585919782993928) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3359103)) (node (node (lf 128105521160359) (lf 136351120162936) (lf 128105521160359) (lf 128105521160359)) (node (lf 16309199059) (lf 1071941932593037320) (lf 16309199059) (lf 16309199059)) (node (lf 16711868599) (lf 1153030366190682132) (lf 16711868599) (lf 16711868599)) (lf 13087604832))) (node (node (node (lf 4630683653) (lf 11274534940) (lf 4630683653) (lf 4630683653)) (node (lf 7010591510958326464662) (lf 954875282731991116) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510338135) (lf 1130504672546062372) (lf 6510338135) (lf 6510338135)) (node (lf 3211529) (lf 1099005866386817128) (lf 3211529) (lf 3211529))) (node (node (lf 2080497671) (lf 1135019264605519900) (lf 2080497671) (lf 2080497671)) (node (lf 2105535) (lf 1135023666007867476) (lf 2105535) (lf 2105535)) (node (lf 6912794663) (lf 1071965573368102982) (lf 6912794663) (lf 6912794663)) (lf 3359055)) (node (node (lf 10551960965571011592206) (lf 100062001020958) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1044949476249747652) (lf 1117009263874179150) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 909417) (lf 8560181037701221892104) (lf 909417) (lf 909417)) (lf 11678277660)) (node (node (lf 15772000427) (lf 918844286421270600) (lf 15772000427) (lf 15772000427)) (node (lf 121510330671253) (lf 891797947766325260) (lf 121510330671253) (lf 121510330671253)) (node (lf 66528306077753) (lf 936849888569131044) (lf 66528306077753) (lf 66528306077753)) (lf 116559775957027))) (node (node (node (lf 4764803079) (lf 112161460944924) (lf 4764803079) (lf 4764803079)) (node (lf 12416622761) (lf 1144030865128407124) (lf 12416622761) (lf 12416622761)) (node (lf 193520556802136) (lf 1130504672680280102) (lf 193520556802136) (lf 193520556802136)) (lf 3359007)) (node (node (lf 12013707411) (lf 138546787385372) (lf 12013707411) (lf 12013707411)) (node (lf 97926681115943860034904130) (lf 7896107282434980642868) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 128108608430249) (lf 17181573275) (lf 128108608430249) (lf 128108608430249)) (lf 3318163)) (node (node (lf 10773348927598900822020) (lf 963886874261880862) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 114912724082885) (lf 9372062999808240975958) (lf 114912724082885) (lf 114912724082885)) (node (lf 112434528969722038816768052) (lf 1153003977374351372) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 138546787147804)) (node (node (lf 1071961176664260774) (lf 963886879764824148) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430036119) (lf 738675560569667598) (lf 14430036119) (lf 14430036119)) (node (lf 1153058410180968632) (lf 882796792335859750) (lf 1153058410180968632) (lf 1153058410180968632)) (lf 117659421818915))) (node (node (node (lf 13356032135) (lf 138550008840220) (lf 13356032135) (lf 13356032135)) (node (lf 1548459) (lf 963869287981432884) (lf 1548459) (lf 1548459)) (node (lf 1925315) (lf 114361558589496) (lf 1925315) (lf 1925315)) (lf 3309867)) (node (node (lf 954862087049461892) (lf 11678351390) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 98531217785703672605851654) (lf 9298059833138968330294) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9224444023324234301610) (lf 1130537662458789992) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3457393)) (node (node (lf 1324114368157466630) (lf 100067102228534) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 8707854109071898132620) (lf 747682759421771784) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104664330421) (lf 1153003977508569102) (lf 139104664330421) (lf 139104664330421)) (lf 136347495456798)) (node (node (lf 31339638464533) (lf 11678351438) (lf 31339638464533) (lf 31339638464533)) (node (lf 104576584825608356753915930) (lf 698140415546802196) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9445872513900345131228) (lf 140751448506424) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 109964249792584)))) (node (node (node (node (lf 1597579) (lf 139651063988302) (lf 1597579) (lf 1597579)) (node (lf 9002857885867424645268) (lf 963870387358842934) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510321693) (lf 1130493676490096662) (lf 6510321693) (lf 6510321693)) (node (lf 3260675) (lf 1044949476047650886) (lf 3260675) (lf 3260675))) (node (node (lf 1946263557) (lf 963870381587218460) (lf 1946263557) (lf 1946263557)) (node (lf 12685058221) (lf 112161863761996) (lf 12685058221) (lf 12685058221)) (node (lf 16443613413) (lf 1130537660042870852) (lf 16443613413) (lf 16443613413)) (lf 3342661)) (node (node (lf 1515669) (lf 138550143057950) (lf 1515669) (lf 1515669)) (node (lf 12101532535098123534404) (lf 9372081006510169096264) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7449927759) (lf 936838891573641224) (lf 7449927759) (lf 7449927759)) (lf 3473791)) (node (node (lf 128104447385737) (lf 900818892795478068) (lf 128104447385737) (lf 128104447385737)) (node (lf 1744981) (lf 140747891343368) (lf 1744981) (lf 1744981)) (node (lf 17114652887) (lf 936838892513165334) (lf 17114652887) (lf 17114652887)) (lf 11678351523))) (node (node (node (lf 11074084997) (lf 100059182252060) (lf 11074084997) (lf 11074084997)) (node (lf 1405189058262908980) (lf 1135019267827138636) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 6376054863) (lf 1130512369127571492) (lf 6376054863) (lf 6376054863)) (node (lf 3457297) (lf 140753461969006) (lf 3457297) (lf 3457297))) (node (node (lf 95667109314694) (lf 136347495546908) (lf 95667109314694) (lf 95667109314694)) (node (lf 140750240579768) (lf 1135024765519495254) (lf 140750240579768) (lf 140750240579768)) (node (lf 15638257831) (lf 140750777180230) (lf 15638257831) (lf 15638257831)) (lf 3391829)) (node (node (lf 319523) (lf 1135017065582231582) (lf 319523) (lf 319523)) (node (lf 1044949476249731208) (lf 139646433230926) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16443662515) (lf 1098992667415445512) (lf 16443662515) (lf 16443662515)) (lf 107214597963804)) (node (node (lf 130303739125901) (lf 1117002670025932872) (lf 130303739125901) (lf 130303739125901)) (node (lf 1098999269653364884) (lf 137998105247756) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1693419988130136120) (lf 936857585150640164) (lf 1693419988130136120) (lf 1693419988130136120)) (lf 117659287601187))) (node (node (node (lf 2617434119) (lf 136350717116444) (lf 2617434119) (lf 2617434119)) (node (lf 16711622837) (lf 1144031964640034902) (lf 16711622837) (lf 16711622837)) (node (lf 942183) (lf 114360350629926) (lf 942183) (lf 942183)) (lf 3490079)) (node (node (lf 1220629) (lf 1144052852273938460) (lf 1220629) (lf 1220629)) (node (lf 97926681115943859833552900) (lf 9150539922645040398388) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 136904835670185) (lf 138004279394392) (lf 136904835670185) (lf 136904835670185)) (lf 3473761)) (node (node (lf 99517145063557) (lf 117654187327518) (lf 99517145063557) (lf 99517145063557)) (node (lf 112713566560397) (lf 1144052852273938528) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905641320629) (lf 8781478918390379118604) (lf 136905641320629) (lf 136905641320629)) (lf 13087604766)) (node (node (lf 8781505959233624260750) (lf 117659019247702) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 66526426882133) (lf 882790748645785614) (lf 66526426882133) (lf 66526426882133)) (node (lf 2072827) (lf 140751448358950) (lf 2072827) (lf 2072827)) (lf 138551552753788))) (node (node (node (lf 11342520455) (lf 109962840309788) (lf 11342520455) (lf 11342520455)) (node (lf 1564843) (lf 1144013273076580404) (lf 1564843) (lf 1564843)) (node (lf 8929278100447367282850) (lf 1062950677531951160) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3506485)) (node (node (lf 47830836371463) (lf 112161729380382) (lf 47830836371463) (lf 47830836371463)) (node (lf 1035945575462789314) (lf 9371864823832450269238) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 8389501005) (lf 1099008061853302892) (lf 8389501005) (lf 8389501005)) (lf 3309941)) (node (node (lf 127005338443943) (lf 117659288272982) (lf 127005338443943) (lf 127005338443943)) (node (lf 61028197523471) (lf 882790748243132424) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298276040563618382004) (lf 9002839848374808018958) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 139651063988254)) (node (node (lf 93089501971846011145191444) (lf 136351120195704) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 2056413) (lf 1130494775867523092) (lf 2056413) (lf 2056413)) (node (lf 9335178535360133824700) (lf 936857587298123844) (lf 9335178535360133824700) (lf 9335178535360133824700)) (lf 112163272900684))))))
set_option maxRecDepth 524288 in
private def p25766 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x191222ec45d08b23e8611181789f1f0b2c0238f8e9f3f088c7bb4f9d878e16aa7cdc0d502053e66238847300453e5e7b88f699ed21a9a7cac05700f93e4e02a807c9f2318dc03e4f8f86de0baa7c6c0d11ab200b40148dbb1b1e3e261b78f889eb703447ad8d589f03126c7c04f8b823e01f40148d8e9f13010c0678f1d1af13e1e02180a88467161c23f422f845e08cc148469d828e0632312c6250d390c9625e83251f0b126c2734f8389de144a7c0c32509c13dfe161802d05b93df6277852a9ef712e42954f619ec2143a7bcc53d0be615ea7bbc3d71b3d3dd632686589e0f06ec14846999e0e1a627b9c02d1ebd3dc609f84b702f13b0625f8ec082ef1a9c7b481769edf074c6e44f438b923732782c4b1044616ec7a18f051ecd3db63838f6b8c6a01f27b4c6d70ce53d9626086091eca3c927b3c48309a13d9623a85309ec7134417b8ef90dd53d8623a857a9ebf0b0c24883a505b93d760678d789eb7033c78d8d789dfb0b341938efc9eb301dc75b4f578a7a129423f4f55823a363a7a9c3a705b91b9e16586e69ea3010c78e4f4f9e6e015c3788f4d80fa3d2e36b863a9e93131c03583049e8f00ec0554f458932174c2734eef827a3bba7a1c13f1e793d0609f81769e7f04fc785c1771e1601f279ec4b100be05e279dc53d0b8e16b279cc2cd05fd3a5e09f80d5044605e408186710b0b1bd4323421f80e20c0a10dc21f04ea086a2bfc0771d2d14662c284670afd145628c84650a293cde25784d09e6b170c6e64f33895205ba1d9c3b308293cc604880a69e5f14f42be4f2d856608da6fac47d004537ce6fa8f2d1be638aa796cdf51bdd37ce2dc8e369be337bc6f985331be1054e09e803102a537d66fa8e2f0b6e37b26fac5bb0b6a37d22d7c53d1e4902fe04880be8157024405545ab8b5611bc2d74f2b828e063a794c2af1d591c8e2908e2c8d231c8c13886950d213c9e38e86838e061a0a792c4c10c1216a2791c1c7039e06d40544f218b52169c11a83d89e3f08b41ec4f1d812202a2384c12d01511bee38486fa9e3702440604f19829206d40114f17802e11fa78ac4b705ef0b1417b4f13858a018c17c4f118cce1bf637a86fc9e1f07941484f0d828e131423f4f0b8a5e18d2784c06501293c1e38486369e0b14bc3754f038d421c1c31a4f018366075277fcc8503ee306277ec04105d93bee23f85e30a821052386c4b909c51c061798e1e82af04f474681568c571c3431586db08a118b631687008bd310742f442db85860b6a77cc7070d413bde09e81529deb075429545eb8bb60a542f54ef389721382778c52b03660a42777c1f7091200d40aa4eed890e0c5c2684eeb847e19b43838684812b06cc04a80be9dd315dc2fd40b18686106c1a940ad815a002c0584ee78ae6158423f46018bba1802772c2b10c193b8e1e88e8f0cb53b860938451075204ca2fec4310bf93b7e2908e3e9dbb177c2fd85fd0a7a127c23f4edb828a00fc253820f033605b230ec01b002a030230dc0070c3a186a76cc4530c0e3b5e38b86d89dab12740ca84e49d83051c114819703190ed6244815287630ec41da841483a312fc0c64005812a074405f4001800a00047604ed383da0a42365c6650d0d188631086cb07d93b4651e88748d131bd43444ecf8596051402680228dff0c9476146418e121902312c6250dfd2fc65f98bf108293b3633286ec9d9712a402682ea9d931b5c34e4ec789860c1a332c7090cc93b161948ec3897a3af2335c0d7052118a6314866a813304b404c4ec1890e134474482dc9d7f1bd43654097812e030256fc1fb15bd0c0616683009d7b0b341814eb7859a3ada75dc15b00453ae6215841f14c53ace21e8447148d195e75986569ca7146c0ed465d870618bc32e46338c66195a2f4c5db0bd11aee72986ba831f13240c74eb789960c0a75ac147031d1ade35b8eb38e321b62758c0ef01e6008a757c5430b593ab60d981da9d5710b41de4ea9898e3a9e16683069d4b3a442294ea389960c1a750c1470996063a74fc7190d6d190e37a86429d3b14f42bd4e9b8bbe17f274cc7090d313a5e265818c8d871c643614e958c9a1b6a317c62f0d7518ce3198e938db2114a748ce4f0db53a3e31686c49d1b1a7436b86689d170a6c73746c987da1a6438486c88c9f19f4381864e9d131a6438486ec9d0f04b40604e858a9e0a542f64e838366075a275c1b30a1605740e344e989d2118c2754e8188de11d42934e7f88c611942934e7d838a0a440a681e1040139ee31887129cf3026c73bc4f91cdd39d626085a88def18bc37b4e738bba111429086009ccf0a4c7334e718292052c1484e6f8366072a736c66d0e0e1a5a735c5df054614342ff4e558bb63952734c06d0181399e2ed842b0a9e17b2326c70f0c9939960ac829f038919ee387867a9cc70b3c16884149cc30e4c1e84e5f81be151c1df4e5d80ea0c0a72dc1e51cb306cc14f82909caf049c21581329cab10ac2f646e7894a0bb2297c7070cd914b6296846d0a5d031e05d8e4a818b031400980c68c33186437384609ca71be438f4e51872a0efa727c70f0e19392e2ee8e4a9c9b1c6432b4e4b888e04a429082ab0c0e04ec724c7210cbf1b8c32f47178e321c5a723c09b0395254e14f81c68ca710e421e89528c6318c43294a3d814228f222bc43908a5115622b83ef08a9) (q (ReplayFast.packedGroup 6 0xb3403a81d11b6e16ec2bf8db3027e12c41118f3d0cea1a4c36686f31dda13446dd8481064e3bf41cf83ed0deb0f1c7a4457f8afe01d437a818c9a3f01ac75e457f9b6e06346e18075010e0c9c6dd8dcd0c9237242bf8dbb00ea170c08e83c11f5919260e885bb00ea12b43698f548aff07446db8dc30b76367c0c681470afe08846dd84871b9a0b0c03a811d1b1e1924322853d078e0c124dfc0370cd91c1e2618ebc8deb01ac75b46c789423e3a350c2b31cb5191e3498674831b01d408e818c860b1304182418d831a0bb60918074831b363c0e88dbf095e36dc6e1818d1b66347c4df418d9b7e07446db8dc30b760c446c784af058a01d40a380691a3e367c1e682f90d421a9426487070dea1b1c32383ed1f360e7c1d483a70442372c6dd818d094a0b2c020808705d9347e08b8074937f367c1e68e968da700dc7768e890cd91b161fb86c507a11afe36d868b8e1e1afa336c2c3090e3d4a31dc02d00f90ede1628f3487670edc1d942dd85860b720bcc13f02f118e609f84b11f4105de09f81771f610c1e2608f7c860b18242d3418f80e6051c11a818e8607127c7bc40759a3e370c03a8305060e07441e383031b7e35646d986d3063a3e2c0e884b10c761b5c3398fc31f750c1e68f8dc300ea074426681a7078e0c0c6df84cb1f750c1668f8dc300ea0f1c1818dbf03a213346db81ad1eee0f1c1818dbf03a20c7402983051b6604fc2588f9f1e0a05e46e3866d1f1a3db2182c053078e0c0c6df81d1063a051c2bf8221060a363c183807d1b8a00b46dd4307844207442dd863b0dae1a2c120430580a63ed431c8f9a8607074418e82c5095e015c18182f885ff12142da8f3680eb347c6e189bf00ea0c1436981d1063a35646d9830705fe19b2183c1d109620b347e08fc3060d35660a3822b0afd0c164df82cd03a2133475181a680eb26fc0e88d1f1b8613346db8305067e3b1c6ac80751b3d35661668d591b663a8e03b8ea29ab3074418e8f051b8e03447c48d589d8f26fc092807580ea0b340e885371d8e3722182cd1f137e0b34263830500e23d724dfc1d11a3e370c18e8dbf095e015c4df8fbd1b6604fc7e28d8f00523c2a7e2c05703a212bc162831d022a0c0c6cf8f35879a0be24dfcd1f1b7e07446e184cd067a0c746db81ad0b7626fc4dd83cd1b3e04446c780291e9e121479a8dca9f87132c7a08db29f83074403b8fbf1b651b4e02a8fc1028e36ca362c6c50e061b4a7e0c05500a636cc6cf82290afd3efe2588f409f7b13247ddc1d10a7214dc6e38dcd1b923e9e2778f3f8c12149a6e2c04b0596051c06780d11af2356403780910c3a008a181c1d1062a1a8417fc7070c6a01f47c685391b8d074617f8dc50b9a371479f84bd059a07441848fa70606347a7d3cdc51e7e07446e183191f753d0e25e8e5d859a3ef2621c2cd1cb9310602f8e9687a710b41df42ff9e7e371425e81d106120b3417f830380d60c0a17fcfa7002e00247a18d1f1b8a3cfc25e82cd03a20c246218c411b860c646dd849b05da0bac21682ff07a60f542c48415068e11fa17fcf3f059a37140e8830905fd3ef618483029e87347c0e88dc51e86126c6dd83191b853d0e79f8f431b8a12f40e883090346139a7d3cf3f03a20c247618dc49e87371479f84bd059a0744184807706053b6621d8ed89e7f3cfc7a18dc49f0b12441d585569e7f36fc0e88dc51e7e370c189830b1a3e36ec0d084bb1f093e8e00d80c89e7f36fc0e88dc31b6e3cfc6d983131a3e3e9c25b8063079a3e5e74b8f549e7f370c0e88dc506260c2c68f8fa31b751a3638c868d04e118e632386f50c7107460e88f971e7d3eee7ad8dba9f2f01c46bc806b1f2d0bfe25e82fe9f03136c23f4f5b897a3e0279fc1d11e7e048c7ad4fb981aa0e9c01b80ea9eb73d6c0e84fb78a7a169a7adcf3f02323d6c6d98f3f009e367c68f8dbf096e0b146e183cd05f21a8438386351f153ed6014807c9f2f033c68f4f3f9b7e3cfc0348067009e36cc25b8db71b3e0b147cb4fa5879a3e927d9c4971f053ec6259837f05ed3cfe6df804f1f6201cc6d98d1f022212dc6c780291e7d3ec66db8dbf009e367c6e183cd1f4a3d6c6d94fa5858a3e927adcf5b1a3d3eb66c78db71b96086c0fd83ab13453e9625b8fad15bd3d6e0378f5c95bf088c7b841d19b8a3d6c68f8fb51eb6347c6e28123022e0742324cdc31b76363c1d38db71b96086c1e08ade83a336fc32483331b76370c0438db71b3e01841e681d11f4a16cc7d94fa59b6e36fc32480871b3e07446e183cd00c20ccc6dd82c51f4a3d520e8c221044607427d2c64509023eaa324cfa71b6e01847d28089001e010401e8dbb1b1e3edc2d98fb11b8636cc1e684bf031a08843244fb79f4a022401e8d8f008236ec0078061058a370c1e68fb71b6612dc74b4fb7897e06342738221090219127d2c0611f493ed616684bd065a0c0a1e2c1470afd07466d9814703a10f061e083fb07893ece7aa864981aa0e9c08183ed0c921a4c3664fb19b6e088c25b8061058a370c1e682f90d4a1bd4323810301aa3d527d7c2cb05d93eb67b482f89f5712ec2714f978446370c1e68f9705f13ea614281d49f4b0b140cc8db3027e12dc1118fa502f13e9e08b8d9e9f4b19d434986a905f20f346e14fa3897e06647c2c3331f09191601b83a701aa0b7408186970e0e) (ReplayFast.packedGroup 6 0x1c5c81441d983ba09fc0ec45bd899a16f2823c2b50c1906262648188a08b10743595043873a0372820c29d1d3540fe15584490c0d40f62258c42a017037c805503b884e17ba108c2110af91a462ee81e30d22181281cc5431fb9394e0598e52a06f10641f4844ca06b10ec30250338e2e40621aac34306a90f461c983df07a140c62b585faa05f061479644418882181280cc445203140b638a8ff4a0570a542a985ec8e0b11343588704a053111c1559018a04f0b4c1b9502589423eba811c40b06ed1a4e3498350a04303d41df501f82e2089232dc6830cb5407638b8606a0370e6406e46c18caa1b0280cc5210c0d405e0e284a302d9405614b842b09f217ba809c159201e40462f981c6a01f056410b500d872a0f62793cf270449402e2a38218a01301bc011500787c61152802c2ab0c0a392409d50038982169a800c4c71e713ffe04d814d03893ff614281c69ff70e541dd4ff984fe071a7fbc4230a9a17b27fac54d0de53fce15781da8c9f193c1024ff186a61abc3284fef898e347a349c6930e253fb624f857d1fd711d42874fe982f607527f3c62f070505a624e81689e07015418984b700fa3c0c17c4153892a054a364c3a7006e1b2416e4fe59f5a07e43654fe380723eb47468f5e9fc3010c07b4fdf8c6a12dc78a4fdd81ae07c2785c06f1e153e8e0368fa3021d3f6e25c85cf09c53f6603887068cdb00a47da86990cd93a5e1d58e968e3301bc38c4fd7896216ec776414f83ee053a7e6c4a91f993f5629f81f0845301cc114869c9fa70124253821302d93f4624481529f9f12a402682ee9f9b01347d74fcb80fa18dc33281529f930c8c0e84fc7892a3d5a7e2c4951ded3f0e24d832f03a11b9e02586e683a3011c0e84f4f832a3d3a7e0c4b51e813ef6106816c8dff01dc37f4fad83f23eb27ddc4990b9e13827d8c49505b53e6e25e8f9a9f5b124c0aa4fa581ea08627d0c34709ed1b2e365823e9f3f0e9c7a94f9b8652087a7cbc4cb03153e3e1a583889f1b00dc0fb815484871a241214f8b80be088c0bc4f89894e05b2766c039061a05547668f369ef3118c75e4f77853e39ba7b8c0f51ca13dbe08380dc9edb00e424a8f5703ee055a7b1c0631ebb12dc7a04f57874e0b727aac6cb048526fe4df82f89ea7125477b8e8d05b93d3e25f849d1e931a740c5816d0d4205aa79ec4a902d91a96254816a8c430edc1e686210d493cd601b82c301aa1c3c7dc4f3380d63b0a790c6370cca3bda1bdc0551f690dd61ba83fd06f536de3048db69e2b14bc7a04f0b83a6131475a471983a61c621dbc061076d3c1636c84509dfb114433b86da9dd3079410a4ee58992062a770c1bb08fd3b561dc82ee9d9712bc2438f629b7713046dd4ec788060ef2760c4b9092e138a75bc3a707d918e602f86389d4714f42e183049d4312142db84d09d2f124416e4e898082126c1754e85879a3102735c19900d2022272ec4bb0b8a3eda72dc4b71881395617582e9094a0efa373c3b90dcd373608e83be9b9712e42724c3f897613921a4c349013130f661e8c3f0829372624b84e49b8f016c7df4dc59ed236ca6e1c49709c136fe29e85d69ab312dc4df8d589b773a042d34db79d020c1256fc2210b6126fe35486471e811c66262818a8e1f190c00347038b76073a37cc41f1dc11ba62648f208dc70c547a74177896605da370c0631f49074616581d085ff0c4417f46d780aa3d0222ec05f08b91b561658f568da3018c56f43b5827a0ed2367c5df1dd11ad622086008267049c099413b825204ea2f8c5db0be1054609e8150829f04f40a74155827a055209ac127026904be093812e8263049c09842d785860b5a16cc2c305b10b7e16182de827304a409c4137825204da0b9c13f02e50be616282f882eb04fc0ba46038bba180a302c5dd0c091ace2ed8e848bdb176c2f645ef8bb617ba303c5dd0c0d1a5618b89be8607170c18146618d2a198232ac6950ca91ac637186e08d271b8c35a46278d26189a31ec6930c79187e36b861e8c471b5c31146a78dae1a9a357c6f90d651aae37c86aa8c7f1be431f467d8e0619f233bc70f0ced09c638782708d5b1c3c358468f8e321a3a340c7190d011186374846087ef1b541fb468f8d9e0fda33bc6d107ed0d1635783448c3f1ab41a242718d1e09c20d8c6770361001e30f80068c47188c00346278c4e001a02ec05d1f6136ce0318f709b3f0b347a4421f859a087a6c7c1451e6535e624781529ab3018c78a45fd8bbe17f2621c5e11dc91bd625f8ed4800b01bc00240dd82560372306c5e10c19062e0a3818a8313051c0c4416f828a05ba0b6c14502d905a60a2816882d705140b542e985960ba2177c2cb05dd13de2f284f68bf7177c2fd45f98bbe17e22fbc5df0bed07c60a581f08bff177c2ff46f3852e3952175c2cb05d50b9e16582e68da7131c62146cd80e63b02324c0771d4115fe1658eca85db10c473541d186ca0baa0c6c075022e06320e7c3170da5063603a81d100d2367c0c680611b7e132c75e8d9f031a01846df8075064e36ec6e1830903a201646bc84cb05da36dc0348147010e19247b7818a831b0bb403a81d100d206342bf84cb1cb907260e48277039d074617681d08cdb0c5c3364675898e3af20e8c0751b3e36cc02f818d03a212c46db857f06123e5c16686f500e915fe6e18d9f031a))) (q (ReplayFast.packedGroup 6 0xe2c1458279028a11e4841475f894201041988ca08be30a2c13c85f1028a07143c045f184f20a2c10885f1007e0714846875f007a00945fd8ba51806303c7e8831710a219a40508ec91f612fee2078401007a0ef401f8279050e25f442880e7210225d23afc03d007e01ec200840f209a2fec62283bd074e25f22f8c12b025a17c4011472f879a20822f8c469210e05b43af872f04220e2c27c827905020a1c12c811d0f2e086415f841f087a114c2a385f30db61e6c72782970be1421e1458279038a421a66ec30b19b942368468bc11d0e03345f5508d977608441c5828b04f20a0424b833509ca12e425f8c0703ae00fc0e28972a1173a3416d4f7b89de3dea844c60f0bf53b3e14582811d9d2f9e0a2803f00452eee5dd80cd1d0e2f9a843c12b025a1e043c18022a1070714289507983f225d2839c25d034541be5cf85f31735174e13c840109c213942e981a2a0db331418c8c8a9d9f075c83b4cbb804e00b45d94211825a32ec1084d0786fe3b145c1421184222d9c145828120de41dc83c4ce583f629d22e9c5d50ba617ea108c38b09de0844672906d16ce033483f8b68842308445e080d1171d32ee0608cba99cb12e4839430386060c3c18c8caa8607321c1898c8e84230e2c145812b04f204b41088ce51a0e342c76781c50605342e18487071a163e0e18e831b191d342e5c1830d16fd341e5c3821119ca0c2418a8ca71fb2340e0678be699cb0844637831d0a6e33925e3c537196d08461088bc717790c0e2508302978f03445e34cbf8a6e334265dc0cf01a22e8a637c537172d2f1e1088b8a895b13047d3421187160a2c0958279025a08448368b6716fe128476781c516e63f4429b8665172e1bb427784ad0b6a2e6c5cf85f30a2112b6096812b1d9e2dcc2448f37170612b45c346d79d0e2f7a256c3230e0d0c0e1b18f8284230e2c16984ad0b6616ec2da86d70802103c5bd8b9b173e127c181853d0be608441de46d7871612b42da85bb0b6600b46378d0b0d2e14bc29b8d030dae2f1c7ca8cbf19752f1e2638bc69a0714dc2558d02997f10242078cb7197e316c304853d0dd1340e5e3838a98df00b42da84870c6e3a6416e853707be340c25584af096200b424382dd073e420c1668c6e9a0714dc01684870c6e3a6416e839f1a0618d477c8bcf210e420a681cd070606340a843c4c3059a14dc31a852f0c6e3a6424386d718dd2f3e02b82f8978f2f3c7d38bc6979f03445e74d0b805a1a5468580d11761342e0688ba5022a01f40298ba8895b121c09584ad09a2073c3768e990cca41b45b38b6b0066054c16e8f5f16e60e7c5cd80490427084c07b44ad895612b4843906d1a15421e5e38b969a173e9c5cf4c6f805a3dcc16e839f18de340c7d38d0a98df127c29e83031a0e31bc842c4ef1e19420e65f8303197541ee16582cd067541d61e687f48fe704ac09687f30fea008a7ccc4a1194137d6095812d08f637d2650c36305d5301e095812d1f312f2e7438bee94530c2c670438b87162f1474380cd17dd1ebe29b8cfa87171ebc13c828b0396104c200840f194241b45e5907b008200fc01e8379077a0e2c5148c8b066a41d2514c34f146e420c0668e8717a10e2e2078401008200f41de841306f200fc5e5838b069e28dc8418c0f14521c1c603508390d609e414380e7141242060918214871701041c58c8a9453104c20082d306160de4514507b8f5e328483682790516072c5e58e8720f303345b44bcb882610045b38041007e00f41bc853917822f2c83d9079174a2ecc200840f177a0ef41d38a36a0f712e419a8fbb179d2f2e5d28bab176609e42008287081e2f2c10e83c320f541b6068906ca0ff04b4064c1d3019141f606081daa0f70eac0fe8a0c99430a2c1408ca120df3a1c0ed504da09a01340208b72a09b2dfc01f8c3899431ebc13c828b039614d46504fcb887a41325e3c0d1178d32866508041172e104c2048401081e04b406780c917e132865e3841308020de464d834f13e91ebe65082790516072c0958281025a41ec3d7906f03ae051c011907d1f9614d45e3507d8e6a02845e2507b994209e414581cb082604ac1408401025a0de41658023028e075c8375077825a032277ac28b05023bd2650c2790516072c6508e8720ed1ebe095812d0f5e1ec4011507997760d3c645507785160a040ea906ea0e70a2c140852b20e33a1c0ea4fdb9e2a198a650c41302561004096814700460b2c1bc8ca1178a1ec47e5c0a10e693286200841305960de483987b1194241c4200841305960de43d88ca1176600e41668bb7091e11a4262827909fe2f3c3e585ff1fb63eec0cc83091dee2d9c33480571e9932862478469059a0b2c2628279080200c41a78c870a72324c27f8ca10f9617fc7ed8fbb03320c245bf80571f9541ce23482cb20e61ec41a78c3902d6065483ac539192541ce5d5816b032a41c629c8bc0a0df04ac09687a10f3e008a836c12d019e03045d146cf885e0a84367506b82f6094c0d5506985a20b341ec50678942127c1dd50658bca13d627a8414a0c705240a381d4a0c310ec2ee8127083e19da82fc395077941760dc81daa0b7158c2ba847ea0b310ec81a90579dae114282ac46f08c6160281ac2a92069414e74a8450a0a33a54229504f817604ec32b8454a09b04ec825c65708a141261c7837483bb) (q (ReplayFast.packedGroup 6 0x3a410984130812100420780cf0a6e2fc4668838b175700247434ba98e122e8e1b5836f19152e4e0e180ae96df14a476e4b37890e0b6a294c4ef0c1214a254bcbd700ba313a514c3230e5d1ebe75285ee8e5f0d8c2bf466d808a19b22eac4970baa138a34ccb4d0a422cda312c6251f0919b625181c302d518f6004803b02a50e2e1b5870886ff04ac096847708f2008a109c37f199a0e2c5c9832b19660cd467784af19c21ebc64b8213189a1254184863d0d2e3a6477c86ed076e3cdc61785bb023631fa31ec37f199a0e2c5c9832b19660cd46778ce10f5e325c1098c4d092a00e4184812b05ba3d5c1cf8c15007a03dc09081f318fe16ec766438b99c20e2c65980570f5e325c1098c4d00720dfc1848409081e18f461783d900fa0dfc03d838b0f5e0cec6598c970426313424a8039061209e420086370c6a3a6477c8f7305ba0edc67f839f0966126429e85c51cba33ec2bd86091d3518f61c58cb300ae1ebc64b8213189a125401c837f0612044460a8f570d323ed21c5c7af192e084c626803906fe0c241c5807d0c7a30541098c4d06fe1ebc64b849500720c2409586371d32199416e8155073e07cc07b8fe116dd0e2e31e8c15059a013c02a8c67174a010c1c5463d999a0dfc1948cef19c21ebc64b83090cda013c0288bca8427084c00480450715084e3d78c9706fe0c24666821319de0cd41948b93196600b402b863d0e5e3f4c0ca8a2900f91cbe666837f042633bc19a8b93065232cc02b8309182a1cbc0ca8fb514533f7c633472f842633bc31e85c5093a3eaa31ec21319de0dfc6668ce1065232cc19a8b9306121ebc64b8cff1ee61a7c31e80570c75084e0a287af192e0dfc666812b08121004207812d04262e4c1958ce1196628a467f83bb074a2a5c0408113004630bc834872e952f33341bf8213172633845148cff0b6a1ebc64b832b196612bc54b4a2986fe33341098b93065632cc2578ce10f5e325c76d8c7f0b7628a454bc1cf182928a60438fd284271ebc64b8487028a0dfc184812b025a00b45148cb3059a008c670804f0cda305403e86371d320b747b9839f042633fa514c4af0f5e325c2438a29019612bc5f780570f5e325c016837f06123dac02b852f1d0e01bc7a08c669453015c3d78c97005a0dfc184812d178a033c5f780a91d0e0d2c03782db18ce3c5434b437f86fe325c3d7cccd175a03a21bfc7af06fe01bc0348bef019e2e4a1bfc7af14522e4c0168a9718ce2e4c659837f19c12a5e5148b930f5e01c45d5437f86fe30bc0368baa945328a43d7828b08120a04207806500d6019c0ea8cb3185e33841ec83cd152d28a65148b9306323382514c7af00d628a465947af87162ea46778ba319661c1c3d74bad808e0d943844ba3975233bc6668bb106ca325c18682f1051609e4204840f025a2eb45c9803b014e338408b81c7185e0f6483a8ba297630a2c13c812d015202b402281c685ef0c3c17b4ba997522e4c5d6ce871757033c5f74ba997520e2c01d808897530a2c13c812d033e054c0e3803b014d2e96095812d028e01dc0114ba3825604b45f34b6f80120e2a5b3c20d077d2be6224813a931733447e08c5e8fe710ac14b85ee8fdb01dc7cb47e3885617ba387cfdb1af11b5e7d38edc8c8308dc111898a8c371c3c07545f189863df2108c363039504fe2628f7c81d3084407480cd019e2d9a074c21102a603a45b38ba300e201bc0368bb7175a2ea409f8bb1177a0c4c370413f827e2ef41bfc3cd1e0504fe014811f174903a610880d116d208440688b8b01a208440a98071170601bc5bb84b7027e0b140368b6f009e002414582790812103c1e683d906fe047c5b580d5005e3d0433786730c82186c353809d05f203a4438830906160e7c0e5902516fd0dfe068821116de0f345bb84b7170e054c027828b04f20a041438b7b046e088c368889f0ce602843538a1f15f20be40e5830b06c62dfa108c15300ce01a4035806506fe08442f883cd0246047436b80cd17ba2f6472d8bd08daf2ec45d68e5b174917c65db80cd17c50dfe5d480cd17a508465de80cd17d1054e5dd821102a60e2c3af80870be1054e1c5821117761d7c2f882790516054c0e2815b180e05740a28df506fe141423f82cd0336067c0c9815908120a04143840f022e047475587d1046e0f643f887410eca1f8c3f687f301ce04045fb4153871608445dd875f0be204ac0968153028a00fc0cf8023059a1f443d5415397560dfc1a5838b04222eec3af80cd17662f040a986d697833a1c5eb415380721254845815297672eac066838b04222eec3af8e8717be2fa418b830b17d63b145f14bab871608445dd875f17662eac5de8bc1177a2ecc091811d17623db45d24bc1862e0c2c5e08ec5176d0dfe1c5821117761d7c2f8808306fd1f465e387d1061a0c5c6554bc7990e324c1888c8e8fa33374657437f825604b41bf846908d6008a1bfc38b04222eec3af85f1051604ac13c812d17f6008c23b837f033e420a1bfc12d02562fec01184770716144c096812b17f6008c1668c07071608445dd875f0be20a2c13c8281038a064c5e387d1190e31140eb8c9b20ee0dfc5ef4bc785160a0460782cd195e0a2c14081d719e641dc5f5837f86fe1f4a3e8c2cd05160a0465081d70fa20c345e34ca1980e31161458281181f3a1c0ea8f7c97f7) (ReplayFast.packedGroup 6 0x157a5d5c571077d2ea60f38b72974b10dc20f845097372efc5de84148c373b8c09c408d811a00bc30d4b97887a17742298ed90db2146c7268f29016604ea5c7c45117173b5c3024b8787b639825c1c2b31fd12dfe2b8902096f715ac2fc4b77850a09d40ac81c696e7075c0ed809120112dbe14f8ffd042d2dae215813496d314342fe455f814204d21b6c55f08fd08ce2c6823282df01140e1816e86bb0d741b684149317127c84247d1805a121c257807d0dc618dc31a8e991df20b741ef8bce8daf035c7ea463d80aa3efa314c04b1da917c61998f328ba7132434e438b8072125416e437f825604b431443298986149a183c49f1ec1084e0fe81548317002475e41778b6a134209fc5270b1e4002064c5690bf501461b1850e809f01440278b87019201440278b8b01d2084c14582810c7a04fc0ea81db02ee2e3c0c58b83059a2e945e08025008601145bf8d0b16d63e7c5b9418b80a2013c0bb8b8f04262e2c0748311095e0e2c023898a82ef084c064828b050204fc0ed84ef03aa18f4028804f01d20dac5c5849717663f0c762850f16e62dfc5c1803906163d4c1d2906e827f18f40648051009e03a41098177027e12fc5d9818b16de0e2a0c5c4bf0316065c5bd80e91f862dfc5b9814716d22e2c095812d172e341c5cf830717060c2c3e98f6d0046010c5b5430796f63f0c5bf84bf171609e42008287081e0b345d2832900863eec5b583bd042a2e6c1d38ce4827f01440278b8f18de05dc09f821282ef18f4028804f01922da45c5821316ee016c1bf8b830ba62e3c1888177060e2e5a2e9c051009e084c5c5863d01922da45bb805b06fe2e0c0748fc316fe0c2c0bb8f7b172d0dfe074836b0be22e5c29b8b8f06520b34095812d092e12f45d4837f0046143c0a285d28c7b03a410980090715032607482131d0e00241c58051170e013e06481530c7a084c5d5804f06121c241b7834b0716322c36b818c81930204027c0e90c7a084c1c58bab0d8e2eec603804f00d601a40c68bc50fa212e40644bc58e120d2c36b8c8a9777084c31e86c717560e2c5e28bcb01122eec1668ba5024606925ddc70904260d2c5d587d11776312464986d7892a1b5a5e5c63d0e12084c09680a70a0a0e2c027806900ca3bd40644bc5842618f4384812d014e142c27084e50342172413c8281057d2eee09680a90696322c24386d703192e8e0318d588daf00e436b4b9380c605da4c5cb7f090e084c1c58025008601145b58b7300ea3d4c334866507563b243768b9b09a2127c2d98b9f0be600e424a8fb105ba0d2c1cf8f608193084c09680a70386063464580750cc614bc4c5407580723f12028c0e900a20c2410986c720da084c064838a80a3032402880e90716084a028c051194e03a403a8f1b1a0501d60388d0280a303a4109805101922e8c5c9802b00ea084c0648bab825a070c0534b93805600b40968303197630e41b58b929747032410980e907162e8c0748bab1a062ede0378f1a976706543364bab85160a040eb80c51a052e8e074821300a2125c2778bab0a1e14441b581c300ea084c1b584b909de14ac5d181d31a052e8e109836b0696015c62f8ba31eba39b47d8407580f601d25d5c21301d2032409680a90a1a029a54bc0191e2d1b5e16d8e8d1ded0c0e1978f98819300240a98045008e0094028828b050203245d984bf0dae0c0c5d581db0316065c5dd805717a22edc5e2807d179618d477c8a96976f00240a98043176d2f460678bdc97972f1c7a686689777033c5f143038012054c02383028daf01445d984bf0012054c109849709de1b5a5d9cbbb0012054c1098051092e2ecc0048ecf019e2f625ddc0c90012054c0238051042601541818bbb179618d42978fc11e8212dc65b4bcb804a01f25ddc00902a6125c5d9c4ef09721b5e2ea84ef001e004413c84010dad0326004815300a201ec10980c902e22ea402180471916302c023906d00aa01140128fb50c6e3a640c68fc719892dbe0078011092e09e420084ef16de175628780a50a21032602880091d8a2ecc0648051097a00240a980450086011c1098bbb032e175466b4bc7892a3e325ddcc8b1816063463b8f6d19892ece028807b0426317c5d4c4bd0012054c0228497065237242708267034503260048f4300a3084c074805106121b1c7c180c88c530514022802280a30144064c0e9019200240678f1b17d50326109838b19910146074807b042604b402882cd0c520094016802b00522e945d180c9015e2f040e180748c530144074862917662ea45dd8bb3059a2e9483f804717892ea607480510c522ecc1098ba9178232fa5d4cba9178b033c5ef4bc189423f225d9c21317460024384462980a203a41098629001201c41c58d028c532ecc02886291777084c2f8c28b050241c42f84629819e18a25d9c051059a03a45d28045177601dc03d828b05023a1c5d94bbb859a2e94022804300ee41fc5db80cf17ae3e7c5f44bb7819e2f425d9c1db0fda192412981ac975302cc314c53708261024200840f1d0e2fc2064cc391806128c33681c302de08340d5405181d22ecc0288025005a2ea4109405180f6084c096805101520e2c05380c903861a7c314807481930d2c59b8ba280a3011400480510cca0ed40678bc080a33e44096805700aa014462d80c917c518a631483b49767)))) (q (q (ReplayFast.packedGroup 6 0x71c5b78215036e158c2ba811d034606b425f8a971d693b3e0ac8257053e09f413f82ad042a404c7328b690c0b181408e81a29d133fe415f4c9784b2325a730c47108ee149a64bc36d053e265415782bf0c22325c4f34e4b8c220afa724c0f91d9d3726050813086db0db41578f9093170a5c2af482d852e395a302cf8700263ad408e84bf0359108e2e7861686db09642118f91105a18140d9829f02b2071c27c804f02fa0afc7448e65028e1d441b686170bc23c6c72c8ead03d2262c78a821b092e04740d646059f22108c6e481850c0a0a7c15f81470c2e17843cb8f7a9b9320b47308f90992f23bc06389d08c0b0a7c7c882bf0c26108c0a3882d1c92061430285e508ee3dea302c1e5053e37243ba87510c0a20ca581c9371606325c7254e87881e10241ec4e49853e0afc309882d135e279c1548f968847096414f82bf1e9a0a7c7c882bf105a108c7c88e8303660754724882d036607540368f991cc323bc4d7885d13a20a9c14b8c5f1cc21962724c61703660a7c2f080c11d0e3c6c00f81c502ce3c5265bc2ab1c91108e14f82bf196e184c2114cb7996e3e62211cf9f12d62c5446c82a71daa108a7cfce830a363e7c2118717207e24dc1548f329f3f228442482a71c913e660f282369f2f274442e903308453e4612c8f909cdb0a5c2158e6c99df33bc5b54f958e2e2f7a7c8c82d132a3a244434f7d8af6085a7a6c15903463d340d24e8982b20a7c14b8e8917ce08542a380df0de639ec72b4e8988560a5c1428b771cca13e47444f4d9e9a056414f807f010e047410a821b02960a140f38b770b9e126473284e108e211b47be4cb783ca0a7c2e18cb6884710ac14b829f0c961c2c72b8b6b084617bc06f809b043213e414281ca812b025405f81ca9e9b056414f803d00763d326e4c1e51b913c5e78b8d608c0b0aac22486049f1b12ec2d44f85852e395c32a902c9d9b110c1558bdf02023b32765c297190e39ec7654dc99b92162a302c605177a1c6a7c1c03b038920b612c882c9ef71a8467f812d009e03a401184f9014a2ec2724c1b303aa3a0c059851b1c922be2416c82d13c93dae0b38b6e9ebb01a434e4ba9823a0852416c969105a3dea1b6c2af036639940ac8ba906da3daa5d4c159053e06cc0e384f9009e069474184db09aa13bc7ae85e319550db60d98e650076056414f81c702fe047410a836d09de2ea27bdcb5f1eeb2fa405d8b3c905b3dd40ac882f053e1784158882d034606b456281b302fa071c73284f9092e013c78a8f1b1e5120b60ac882f105a0a7c7bd811d010601fc043821b042a12647dd828503ce2ddc2368e651efb008c051850e9ef70564417882d053e069408e80830436085414281e903ce2ddc732898b16e62b127bac29f057e0abc5624f738c9a04c27b5c1ad0b9e2f9c10d81e903ce010c7ae8b729ec306b40d280691e553d760ac84db09aa173c23f84ef16dd3926724903e9e2b0ad478a4f57875217b27a9c3a51bd12bce57984cf16213d36732828504293d0e62f8b3a9e6740644a84ed99db204d2796c5711ab303d410d436d9ab20db410d4f178196349a78ac5250a4632aa781c1610435329e52c8443194d3bde7ba855e9deb398c76e415f82be0852771ce4d18be2cf2770c8d50abe2caa76cc3ef0c093b567268c5f167d2ea613e828517513b3e5df8ecd9c9204e21fdc3fb08160de2765cc15138d3af60c38e829d2f044c0d14e53a07e394c57c4e89813639b62f78e7b16d53986727864d08562dac2f7809b09f23dda6fac5e5036e0a426e4c29f02ce15bc10b4d8f899a06aa6acc1670ade086a685c2f30705341e0ac81a49a07393c2f74cff8256079c72c4cfb88560a5c677813299e701bc0614cef9cf61bca57dc8a10abe2bea672c2e120bd33862bd821899bb317c45e4cd1850a075a666c29f050a081c0e24cc981362daa653ca2114b2329c4834cc5850a09dc1458c9a997f0a1413b8216997703b40114cb782220862659c4df0bad231652380bb120d189631286d68847151c2b885ed0de6108c4624caf83ce008a655c29f1cb239c40f4847e989f16846274c9383ae324c0ed4ca7820204e2650c2b50bc216842cd8c9b9ce23b841484c97960602ec49b4c9380de1a720d3c159034d301e0f48290843b301c10e4c8b955602ec48d4c87938e157c42e4c7f808e0bba637c54108fd319e1b5838c98bf02ec223813a98b7149423f4c4f8b3611fa626c1b71f41312637980df0a8e0f02622c5231f4130e60808443027130be1708c0e982b13fc81d4c0f81ea0f02605c2e10781301e14281cc8b17162c2ca847e980705640d64bfb8366071a2eec5dd1db11f4618687d097ef10e48274bf186263e525f7c4951d992fae1868eca970f10dc5c342138926084a17bc05705ed2fa6224900497cf0a7c807437b863a0dea0a7c035029d2f8e01c8f52806f00dc7ab405b80b63d020d8c14103610d1616383448c3f0b1c30f4bdf855211025bdc2a116f52dae14b8b6a8a5313042944bdd884640aa5ecc3191ee51b5e01b8e9682df128c0b7420b84161b5a314c4a50c511a9602686a497af0ccc7444bd3809a363a5e8c717177d2f2e8148ed708ad2efe2248bbe978b0ad4292817f1d052f0620d8452977f0aac3024bbd852e10ac3268e4f0266402c3794bbb854203d42bb8218976705ec796455f8852) (q (ReplayFast.packedGroup 6 0x5ec74181b31706185c126892b0526146c3ba877309d614341768e6f013625447408f1b088a160408480650216049406f86011ef604ba2d0cac70b422122563c2af05363f1c5638e5d1eea25a272ecd0320112b1e157829b1f8e197c4b490090e2e39cc4a84aab89f205345fd418395562b1a084c2ad049a060c0828109209e072c0e4815b1e31060e72e85a7030608dc0d5828500fe413c0e550758ad20bb2532ce570de6037c5324e7ba02639ec5ee507182b6020c0d6506f828a051c0d2501f8c2a094612882be819310bc0644795849e1e527e3c615194d29460ad80a5039127f601d80a8930312c40bc487390e627f44c08a51053a18447834be986120e3a530c43114c11a46154823b03c604a42248bbf17d21a4438e80b3035e1a0c80f81d495b7031c56d4b5d962a08ec5ae4fc58a7a16a2783c2af1d67098415f4ca784c60afa531c29d0bf5298628385670bed291e38d8bbe944312f423f49078a7a41542d4487390e6298a462c17b0c120762439c8c510e5197e483865f0e422efa483c24d0556112457c8139016603e48388b82918b241c4628a2102be28441538ca714c2196462f8a46994f260448388c514423f140af8a11054e098c309858f194e296432c81010c9a2dac068865b1b46045c6934a658a8e3942462c98113fa05ec12682ad120e057c5088a650b22298432c8f071d662314668c13701f22ecc3048cd09e0f09341568907057e09d475988c51e0e2eca532c907052e10ac8378a650c960aac5b580cd1f8d41c61428bb2a0df241c5e88a648cb70a5c32d439987320e5c0f84ecb81c2039431347958f2a260275ec2ab18be27423cac85d11de0a6c3cb879502be269c15682bf132a06cc81d89e70bc2184c76589e31cce1c4c3188b6b013603a473782910a1614140f68c5b1d7a11fa836c18503a9418e0d98e6f038e011482ec49d02d9413e05280a300463ac40f5810520354136733854f0e221c4c33e863116d6026c0748e7c867f047419f503b836639e438d86591ca540ce32a87150d662b0a816ccef15b540ae72b8db9204307f4379456d8ada175a4d7c9af1cf2196467789d0a0270a4c21280e7026529867278a609cf30a5c215864d1c9e39e2729c2ab1ca5403e597900b931639ec60a4c39854e30e2530ce6714c1402614b842b0c961c2c73ccb6b1cf217ba802c64d02653cf60268f3c8cb719347278e5703f61bca113c1010886089c32d81389ff312642be4fe9855e0afa7f0c56d08fd3e260e581c7008a3e227cfc01d001e02a22acc2d105960eea2aac0450086085222dc55908b6155262dc52318b52c0e262852682bf09640af436d96062c520afcf9f055e057c1508e4b06d93f7e00f8011014d3f6e22482ab02713f461508577085e17fa57cc2ab15f13e5e216837908160f0a7a6c16b007e0852799cee30c953c1e07c81369e07127424c821a967b192c7268cef1679057e12c815e9d73146c05981d89d2f0e546b6c2e11d55357e0a4814703ad2ede0ed8bb703ad05ae10a8fb102d52cfe7268cef17a22cfa681ce4d1a062c544b58cef167d340e38b8b0305522f44799436d86da29467e289069477146c30048bd8bca3c1a3e1c395085a0b841dd45a1818e22f20afcf9f06da057c4c082af03ca05ec5d98299057e1f0c51d86170bc218242cd85a103ae33140b08e971f6128ee15781e502f62ecc14c82bf0b86172410c81130355057e7cf82af0532057c07482bf1f2e185c2f08e7106da26045308a211476148c2928a4706da21cc3e18a63053229444838cef0cb2393c5de86f303d2151c781847e99df0a9c62f4a3b86da3e5c0af80e9130233bc0668a3b06da298c43982971d72288453087c31f3e0abc14c82bf0c2e17847388a51120e0a9c6af821904360a140f4816103ae05fc23f8a47188a317c27c8d029abf28841538f4d14c533be5318873052e3ae45308cef16d6195438a85ef0a6a357c2dc8d6c9f2f0a647cf82af057e184c1b68f97019a29945318a2105520db44398eb9052e241c7e3caf90cb2197c72787210bde14d481f4f9785323e7c15782bf0c260db47cb415f85323e7c15782bf06da026c7e386131302057c67785471fa23cc4053906303b6007c09685230a4a301c23f81610436298c5308a5110e53f1e1b6809b1f3e0abc7e38fd11e62029c82e851b1fb6241a7cbca6314ca28844398b6b05523e5a7edca6314ca21cc5b58f7b207d301e2f18c069fa3010c022821a9f8f026c1b6854719dd057e14281b9014e010c0af4cef94c633bc4394fc594ca031c5234fbf83b60754262869c9f770a842b59088947721cc0508a3a900b0e7420a4803900620140114fb1842a129c10c4d039a0619627d3c1a5035a01a475a4aab9236031c5554f9f86da27f27cbc64b0e2e40645234a5181be03d47c28a509f23131c2d44f7b8c621c827a6c5470de61c2c7268eb302753b561fc83bc9d9f10341ff83bc997f0e4c30dc4430c35325e032806903a91816084902e8aeb0a1410481c686db0db414f8c9704ae05642ba82af03660afc8098e65038e07a4284850d0be6086c7a88f8703b6075400f90848aeb0a7c1b68c9704ae056476782bf0c0a07945f382152026158c2ba8149036e04447cc81830fb211fa302c36d192e0a7c12b8ecf057e056476a850d0be632fc10d86051cc93b560ac829f16ee) (ReplayFast.packedGroup 6 0x2c6e150905b0bfd2c5621d8b8e958f05145634b13887a18cc09b4b1185d6003c23f4b07883a107c4304afb83ce3dba579c43d209604da575c579042d2ba620e841f083622da464c41d083e10644644adb8c9a04d2568c04319752b1e0a381a2958b12841734ac3894231fa559c43d1d492aae035803f01112a7e32b8138951310f4825813894f3088c7f249e780da01bc7cc49d19ce232bc14849af84ba341a4d3c0cf1a75265623784630af524ae0a2814b125525ae0368065024925a64b683e912b5259e0ac9072925711f42358f7c9237114c32b813a8a7b086429e88ef9f62338246cc6b108a9235e21b83ce8fc7005400480f68abb15747f0468380e60f622fdc42f1dce17ea136c2970c9a393c5b587e3013609b2112c68304492356253857c84633c8403e40d984620362450cf171b01225e251816d0017002c00480c0910f398c637841490e707c414845678a12159c2fc485d86760e3a424c24f057d036606c867e844f078c1538226906710bc1dd47d98ae23e923cac2af1ca5094615682508e170a74156901e81930a740644679898e3bea1d6c39305aa0eb2328c46309463e9a12ac2551765080e32c867b0405112615584491c922eca2f5c2a316d1060e0ad81828b7f3bdc62f453f8546156c2fd439985460a421bbc3d30816034a1afd0211cad034e216837901a60dda1aac4a50b0107fe251850e825f0f7c2df40d385c20e3a002c0d310e6057c14d8005036604bc3088b6903fe21744d389d1138e0a4c21480a10abe1944357835509f22b6a0ffc2b1035d04be439800501a60a6c097885d13ca23bc4d7887301a60014097879513c904be14d815f021220cc097889711aa235c45088490a9e078c11d82a703fe393466e41ff852a19e43858201155617aa097c8330536057c0978ae912562b4429f9008825f20cc15881af053604240d985e10526098409781ff16262cb44b48b3d0abd07fe14981ff0a9e399c389863115f62dac04d80e904761f620ffc64f165504be5e284eb025e07fc5ad823b162507fe2758293178a06cc2f0815f201239ec72681ff0e2618c45b58e570136037c0fd80e9052207b4443823b160e302c57984e1071e38da0ffce67110d04be0d985e102be23645ad812f01be039c5a3842d03fe03a4737829103da0e6460583c3163613841b184cf1bdd07fe0d981ff081e31dc6b6838e83ff10b42f0829103da0e6460583c306be13841b2836f0c1637c2097cb1312d20a9c0f18293036604bc0e2814d03fe3b8c33c412f962625a4153829301363ccc09748d98366178446c854f1cce1c4c3188b6b013603a43ec48d9a0123934443c96716220a9c7a14833856206bc3048936800b034c1588873000a18444ca81af85363aca002c99501a621cc00281af110d1f6614a8e7d039619f427c87110bd50d7e216841506be0f0a0d7cac502be06bc53c453f9c9a40b20d7c2970bb6049c14d81091586246c544854f1cce078c153823b0e161c44389868d0cfa18c40d7883284db13e40e441ed8a7e15f2002c88702be29e40698873000a2b1414982b1053604242f08e7b0c9e09b45b58e570136037c0fd80e91ce207b40db8a9f0fb2313c0ae850b039107b614d82b10bc2026c074810902be0714148815d03da15f464580c515662a7c6c48c0b071d09b632a87151cce2b0a002c0d310e62364562824d05620a6c14285a3036e05241498109085640cc09a809b019a1f64561891b1576153c73384430e161c44726867d027604dc13680f9040208dc0a68005189e072424f8d7e91b3034c4398ac505260a6c08482b10bc24134561464f852e402a0c1c0a5038904261588613194d034e0c188730212279c0af8aeb11b20a4c069864f165e157c681864a906315141ce81f08c9f2364157829b1062034c58a8fc702be2bac5ae81e3052614341768bfb0a8e05341008d030cf1034e418829b02be2bac46c8293036605ec1268b83126e02cc28d864f01a62cba327c1b317060a4c28682ed17f6072c2a3814d01363c6c032806d205e078409280df0c9e04ba418c29b11b22d7c4b5900910622cfc58a483396d63ffc100483185363c1c5af88d90c2e06cc5c1829b02be2bac73d8b4905262b1c8078937106220cc275904f1cde13bc2c54ac780ca1724835410990e6060c0d9815f021221744d38293158e23bc59d8c870c96393475e4e5384ca0afa59dc2a30a1a3e241764adb9f1217e2563c109030621cc4f288ef10ba2546157829b207525160bd82b3196d24de0bd82b31d051dd66c580cf1a811dce6b580d11a811a0600d867f8a8607c2301c4c108fd1686260852683df178c0f7829088f311cc23c852686db006c00680a88213060c439815f055e168408488971092235432f82ab196e22840b881e304763c9c5df41098b420a6c78382af02be042430b836d15b624aa1b6c1b305260db4301863f0c963b843488afa8c7f393438b8e528c070a4c49b8967128a0aa40f1823b0abe192c38b86810c06089428d81711d050db6149850d05da39bc5fd85470136053431f836d018e1a4459d463f852624dc4b382a903c608ec10086790cfe1c5c3188ed88213168414d82af0366057c0bd865f049a2e0c741892b0166146c1498109128a034e050855f0ca218fc37b80d300f641ac0d184cd02b614ec78e8e7682130a6c783865f055e))) (q (q (ReplayFast.packedGroup 6 0x12ec2d9818d028a3f342bf839f031607ec6cd8f39059616241ea813f08fd062e111823f0d0a062c297845c804b01ec2e4803106121b4c6d6822308b616cc0fc8493004a3ebc1cf823f03171a1c34286fb0a5e322a09fc347076500960128fe4809700c42e48cda80630b2c184845b09763f0c0188f9b00960a0c13d85e3051a179409f847f162205140a38363039a077c3cf404b80623e6c7e185c900962fd40678b9f00d6054a025c3090062012c01883090976062a025c04b08b6171425d8faf05d60d841ab83b317c5012e1ea900080633f0c61f807b0b8a17242d9804b110e067c0188d711aca356c6ae81f909260544331852f0da2045c6ab4031910e1d7c61f819f0b6617242e2807b009600c46f28db51bc607e47aa8d788063221c61f819f00f617242d9824100620cca120c8870b6617242e2807b1a3625ec7148241022e36c24bdc5b303f225ea68dcc3f033e01ec2e485b306670ccc12081171b41221e44385c91f863522443c5c90b8a36742d9845b00f630fc0258fc30b9a12ec69c8d231a262e7c5d083090b66068c563872f1f9a15fc1b08357048234740888d1b07a639440fd8403072e221c18182210b6231140668fa31a310c0e7758db284831b4411186710d120902025cfc30612066437a8d811b3a358402583031a8e35266d183131b81351e6898d4700623f9411080cd1a323c2c29a8d489ac335846e98dab1a363d541094dab805636ac7d64dd39a8a37060688d6e9b5719a47a58bf11b4703446b24d9d9c86352c1898e28987f0c2422d8c3e9b23350471883131c4136066908dcf06263702387c70f1c4135860fb81f91b39349e70283191c492d7e6c683191b0527b66a08e310632383a450c8a11a8a0c3c70a48a186160c4c698470f9c620bc46d545f19c22373a199c5f11b8101ee22d84bb06660c24272833313da17342e48df908b61c3c69383131bee37ac7e4807a8e1f17c40cf81991bd636e46e98063096e37dc3af8fc31bf61c3c6b043338b9a17244508d271bb617242e689ed1142349c2f88deb08b637e42e28dfd06662d7c25d85b309ca06646e984b70c4122862e485cd114203446b048a18b9217344f68fc31bed01ee03d88a11f3637da5f1ce511e712d7e1cf83a91f5e012c6c849ed8b9a17142e48dfd1bf216cc6f48b5f13da2f8c6938bd90d363afc06880cf1ac236046fb80911f3637ac6f88e691b4537c61e683ec97c717342e48be31bed377625b8f129bb7045c6d14be388b612ec19a84e513da17242e285cd1bf22d7c6f4819f17c636e24f6c5cd0b9237a46fc84bb061227b26e8cdeb061637a26d5ce0f06163882645c55708be3e2a637c18d1c5e36ac53c8ddc971f01ac7624b5f9ea637f24f6c30b0632349c68f8dea93cb376c1858dd893a70e3c71849cd871e37da4dbc43d1915268621d8b5e91d310b41dd48e7831a39040fc8df689b3165c1e2445b8b9217142e684d9093a125c24d84db08b623a424085b31342001420e89b7073e0f9c63789790b1e239c5c78b97131926de00289b7138f0a6c74449b792f225f41f0842d1ff625fa4d0c34b1c2a390c4d08e150aa637e46e780391eaa05524d0cdcf1c8637e401c8fad1d1a0b7a474c8e909fe16cc7228dfb1ba238640fc803912f73d547d648e99be226dc4e38b5712f60f844e2858f1a0623a464589cc92f7373c7218df903f225ec5b789a088b7171424b85c909b6126c24e84d90b9a274c6f889c113ca2d5c22d83e113c2163c47989ed1a06322a22dcdf1139627042d98389031a38bc7038ded03f20b5403a8f1108b5274e26d84d90b8a125c2e48df11382126c4f28e2313a6276c21683c10776037c205839506f2278404d843710c22c1c829813093a737c443089e50832270471189d3071e10e41ba8e2f1c0e113c04d83ab1ee61b6a711c3e107ce27844ed842d1ff538466e0830b1b7937c614e85f8843b0a7c0ac821c889b10ac2268e910de537be0f282491f49032630a80c89b9316ec7184d7f8a023e826afc5070ae617fa6a7c2ab0881350e21b83e308a134d614981329a5b10a46e44d1784ce32ca3e8c0570fa12fc60158bf08acf0a8c2b345af8b8616ba622c1bb1889084e01a821285170a2c02784f904f2072a5cbc2ab172d2dce6af8b728c8b0b0c32247af883a1eba0f7c12b03dd344615382ab151d343e24c8f6a96bb10ec5ae84509a0f085c37382149a0710ec21e88f499c3097c796482187c20f9c4104afb81da2bea49ad035126933763a487590a9a1d5265dc43b087a10dc4b24caf977a2dac1428e4689cf2b1c2734ca7819e03346874c8b97a23a4a54fca9f08a5321e265847e98ff10f48284c778db6114a5c5cb8b1a2e03446a74ac386de2b0a637cc6f13720f6c4dd4c6f87ce0f844eb4b8f93860f9c4ee49a7934e36125a2cb3f1a5a2d146a14b8b819a033c6884b6988160ff41df4b5f9716114a5aed01d0db12d1e0a28b4696b715fc1e04b57883a106c4e548ad883a107c4564b49850a07946494165815205947fe85548c6718cc57c4b3f967e38441878e22968f05240e34b45861a34d259fc3150636380259ec4f9009d2bee1ce8afa90ab21541f5885e965f04347cc4b2d8932127410b48b1883e106c20c88b092af2cb41f183e912ad2cb64ac83db12c115d614f857496572cac1f183e916892cae5ab83db1699) (ReplayFast.packedGroup 6 0x30fa37ecca90986124a31ecbf30be10f561ea88e71985145e24184851a0233545148cbc86df12a42f285df041e05646808bcd06de145a31dc20f11a912d631e845f896a117c0cd819d192a2f8c5d38173172209740168c6500aa178c2ef88d519ee1bf403e44b598622f8c0cd819d02e62e44632805519ea3f043398f4b096a18ec64a44b598ca015467a8fc10ce603445e186a7096a12a47e48cdf19620edc5c98c2c987f08345e94c31833606746654be3833606740b98b9117c63254614c31919bd2fce2f2828d050617842618fd903aa14c25f1c19b033a2f8c6588ba304ba2f4a5f1c19d02e62e445eac31319bd2e9e133819a97273194146828303ae33d45c98bed00da034405f8bc2974719a42618cf517462f0c0e1853519e12e8e146827b0136072c5148cca833705cc0cd81aa973f178c2f085a70b520f1c1108a94833712ec0cd48878bbe17162f086168337051424e8a21110e066c0b985e50bc619a423f85c50bc617845cf85c9198529e67a58f928b8b29e418783ff081a2e8c2e485c509be0eec3f88ced074a34325d1c5e30bc22e7e2d3810d0b512a566e28ddc94f3178c2f08c59096e29e42d385a9078e088410f8db31ed22f3a53cc5c91949221e53c8173028a2e4424e84bb0cd22e0451085e50bc611fc5c28b790bca17845cf8a95110d2e7e169821e944317942f182cd14412e3e24186e296bf009c0148ba6897b12f40d54b1197462a662908a98952b0a3414185e10a362e8c0eb85210fc129e60b98d8e93db1bc47a586fe92f70d3c16d48e78bca178419448a1995a324467384c30cd1221e2938b988dff0c6c31d46fd8c6e337c74c8bd88df70c5418d8c888df316cc371468799be0c545c6419b85120a0c11b8173028a06ac24e819a843f087c5c68cad061e324210fc21f17020c4c644421f86160c645c2419b8bca178c20385e1097616c4834847e82e7064c0cd81730612087c08b8fef0d0d16de2db8cc68d0f0a2414182370bc6101c2f0840d07b216c4260845d06221a1629b8ce68c0731ec1888c748b6f0c5c64644938a6e334a1f6c3ed061a0c4464843ed995a0c5c64443d58a6e342210fc117033e064c632819b18fa30b410f8cb1096e047466f8e851825087e0cf819302e6066c08b8c6518fa30b4184821f1fb20f5210fcc6518fa30b41418309051a075410f83d599ea047460984b518820f1c6cf421f8bca17843424173833e064c0cd821f0c0614bc63e8c6502e6045c616417380be088c0b9421f8c0614bc0cd819305060a2408b823707aa12c46e383ed0bc6101c2f0840d17aa087c61383d900c616c47e084c11861087e2638c290656087a1f6c05f1e810f560c981170c063be461083d5092631741db8c6287ab045c0c9819b18ae0a24141823707aa1bbc75f84c7059a17942f181450cd211fc62c84a718da16dc2f185e10b620f1c63183a507d91a1626185308c07067c0c9819b0dd60f5463286970c0632c425b80631e8219cc3538ddd078e1a1c26086690d0a3252343cc65051a0a0c0eb8cf5172603145f646858d2e178c14185e10512169c2d8823719f2170c67b86d70226304a334c5e50bc6051416584a908fd180e0cf81930bca0a34208828f080e0a0c1ff840d028a0b343018c950cf21204253815d19be0eec67b83a51ebe0b5c019834b1786332c7a3832b03aa2a52301c2cd0bca1044147840707fe051425486788be314dc64e45a18a6e33f22abc53918d10f562f285e10b420f52249c4af0962317222fc5e50bc6051416584a90c050ece29c83b288bb14dc65c43d58a6e320c635853919fa0f5464e875f19a50f567eb8ce68767338c3af8cc680bb017429b8bf280bb3be42978dc718d6017462e4361996232541878b90868f121c2428c9e866701a401f819301110c0e27f87ae85bf121c1868f36848312c426841df8b8a3cba0c5c5e11e2904fe21e841d1235016e21e87ae80970a6c73c40318c9a393c35880258df21bca001c07b0b8a17241848c3f004a000c018819f0332377c6ec8de51bc236d424883a500b500c62e48025006222846938d38806317241848025000627b47cd804b1eb2348a001c5b30b92171403d8c3f004a000c707813f1b0600c40678d308063386c0cf8dbd03f200c45c78e04827f386c7cd8e051142067c2f881f90063045c18182231b4d000e2d985c90b8a01ec61f802500620c2418c830b00061b4c3878d391c52067c24883a50be2016e01c8fad0cd23b240c540038b6617242e2807b187e0094018830b06320c2409f8491074a016c0cf89ed1a3a34e4111805f02e619bc3388e990b0a40041e381030006062e7c782de827f16cc2e485c500f630fc012803106160c647148e41171e352a02dc5b30b92171403d8c3f004a00c418583a500b617c46d481f90315016e2d985c90b8a01ec61f802500620e942488319027e00e40fc8fad0316198c3338dad0a5e1bf47cd85571aee117c02d413f8b920c2425d8d1f1a4100c61848e151c8638c401888a11a8a38947cd804b819e2d7a018c19f1b9e00e47d686630a5e00c43698f631c4900c653c8dae804b30fc2e48031004a377c0cc86ff1b2100960188c3f061201ec22d85cd0b8a17240128d910082067c7d788e71c820e7c2d9818b022e36b2012c0310b92335c2e485c50062012c720802506121b4c6d6807b08b6)) (q (ReplayFast.packedGroup 6 0x5e611a8c95005a0bc402680271fa606447678c13074e26e40bc833a8323129c0d341798b66325460983a7022e30b41e6862108b21b220bbc11d182500de1d2849105e2013420385df081a048460980370d36190c75f811b07b230b41e68eb71f72153c5a1402d809a05e416f8267192231ec5b28485095e176475086ed0dd61bc474c8ef91e9605dc0168c11023a2e32016c4af005a3dfc0c88bcf05ee0b6c1c9843f06861084362436f8a5e17942f1878b08fe13247b18c5885bf33a425381a70b8633b2115c5e30bc2132411585a882f308d4178804d004e178c20385e1081a337c64884af05be33a41b781791822012423185a71e3e16a20bcc2f10bc610342f084070dd2318c03186d70d2e14bc77c8ddd078e16ac110817886df172c67642df8b8e0b7a19ac9c11372154c4cf4267846a337a11ecf6318e101260248fbc846b09ec14182350b92173415f4235893a009c7d541a7804e178c2ef8fd31d9e15ea061c1d71319019e01385e50bc600fc19a808909762a5a026c06701860c240268fcd043d0676013841107fe0dcc3368370809b06740268027009203d482e419d809a0c2401384e900ce030c013819d1e7a087a0cec3ff081a2eaa026c04d00ce030c0cacb9119620c4c343404d80ce030c0ca8315009906565c28311171905be37d8b85061a2e02033c0c3004e00fc033905d1e7a05bc1f68cb082df009c0338f3d007e4174061816f07da32520b7c30d02e5019e0b78019018617942f18145032a019c658849d033712ec23f406782de019c0618c2700d231740328be5004e0a0c144819b0472088c11b88e5017626aa0cac16f03e6019c03481950622066c6318c2b0da2088c33886890479066e061830907fe10341f686031f9a3b6c5b3419582de01940338069004e065425d8283051a07540918c2d18ca0a0c144864118f906560b780190bca178c0a2866908fe127464a81738616337a0b7c027007e0c2404440c38612030c0b980271555030e06180ab02de3254055802717461a920b7c0c306120c740ca816f0cd106560ca8c5900ee1c1c2f8419582e218f20b9c0c317020c245c480270d4a12a4146827b1452058e0e881ca8187030c0b18317028a178c2f282cd08fe05be261868482c7030c18b831b06123de40358b8c8187009c0558c2917220c2455540ab828a1274510404d863a32b2013c027032a01340558cb102de1172055c0ab004e06540a284cb0186128c0ae816302e603440678bc31e622fb20c8c0530dfd05ce2f285e10a7214dc2938cfc818717942f182cd190d02ae0268027032a05cc2f285e3028a2e445c282cd099611fc2518539172901360b9804d004e06545c885e50bc214dc5818b98809b009c0ca804d17aa009c05580c282eb0d9466540c380ae01340138195192a00b403e86371d32030c66f8bd919ee170c67c40c38c6a3be4061416f8bca178458140c38bca178c2f084c900aa16a41e3817b179e12cc2988cf4809b009c02680ab899219a2028c5e50bbe3d9c29b8cd300a233f2026c04d0156030c243802d0dc616cc4438d0c8187121c01680570bc6177c25386ff0dc618dc2d98e990af60e7c1ea40ab809a327c25380270bc6178429c8c990a6e3274730908480bb178c2f084c9046a16c2026c315095e009c0c885e30bc201346398ea10dd63be45e783c701a22ed40678be100de0244061817b02fe16c2026c02703220c5402b87d113da013202ac5e30bc200a2026c4af1d4231ea014c4c90b4d009e0b9845f00aa2de40138c59005231743e88c6280530b342f28411051e101c1ff81450cf2128c2ab402780aa117c334802718ba130c0b7402780aa318402a819b08be05cc5bc8c63062a0bc433484ab051a0a0c026802700522ebc5ff83650c5231b417f86eb1df22f3c1db83c71842130411681d71f460172026c0550336117c0b98b79009a06742f183ff0bbe103406880cf175e2f6c1b280ab1ea23f3c0d381c3077e31a446a84830df105be29b8c6a80ab066c133817308be12c402a816f0dd614bc0ba82211df22e341b78b8504420dea25ac4fd05ad0dee2f185e11f210dbe2f083111f3a37720bbc30d0dad05be0b9805508be05bc5c084a902ed0b7e2f185df0c7505de2f285df0a722e240288b9482df05cc0cd805508be12c4243816f05be13445c283090a6e2fcc5cc416f8b66178c2f085371732093473a405588be066c25a866f1d3205dc28b845f02ee0d1c22f84b50a5e1bac02a83151e6e16cc0cd85370a7219cc06886a71bba0f1c2f08b9f0b56130412385a102de2f220bbc19b08be12d43398f4b0a5e1bac02a831502ee1a9c6ee83c701a214e41bd82ff179a0dbc2e8437b8822101c1ff840d06f61bf4671816f17351bf62d9819b0bc2091c2d545d182de34021bdc45f1e6e121467441778952178c2ef820f0b0623541dc85d106f633b202ac4b50a5e1bac3398f4b0cde3a6422f819b02ee1bf402a437b86f6307237ec6fd0cd105de0bb80558a2e0d1c02a88a10dfe2e4e64f85b519212286120831d063614dc45045178bc6177c10784a70b0623541cf85d1194a0f56243831b1efd05de2f185df02ee0f5428b41778bc6177c0bb83d5841e23542e883d482ef12c45c98a290e5e32f4656830902ed2e4e5c98323174f14e465a4b9389520a3413d83ff081a3f340e883bf0396) (ReplayFast.packedGroup 6 0x1fcc06f802f07460ea4071809b09f21a3c1bc808f09da0ffc200854708ee11c423482cd058211ec1658e151c020d1c39283450fca189c12f87b500c6086c10e80511bad0d1e16682cb1c0211dc238837d1e7e384a108c39f068e0b5c21585e7059610cc108833108a61b6c3268e4f105a1bcc1d48c91191e398a1a3c42b024e176c16782cb07f210d410884530db21b6c3268e4f105a2dac37987f3013613e41bc834707460ea4347834d0ffe11dc23882cd05963854700837d1c26182c2934347859e0b2c21a842b07f2084422986db1c9e1fcc27c864d16d6026c1bc820d05ff0bfc400421185960b441218e7b104608442ac4331886e10e421d88110b1e207a197c4f906ea0ca6106880085af0b5c147842b16d6193436d82f085ff0a5c2158303182a13fc1fa869285ef153422642d781360a3c17b80a105ad0bde21584f90fe61c4c35882f188a60b7621e84390ed90b5e147842b05ae0b7421682df102e1f1c22b86db00961f6a16fc42b05be115422983e90872203216fc2970db6393c7fb87bd00961f5216ec28f05ae10ac2f382cb08660b6c10686da85b7114c21e876885af0b3c1658379100e0b5c06f8f85105a200432a87150de6151c2ac42d785960b4416b87130d6211541f483bd10010b5e14b82cb05a21bcc7fb854707862002147c82b0856179c234847b0596090c0af8e7b0d6615f44118713078218c406f882c84cf021c271424382be1fa2106c64d1c9e312441641a78fee10ac10682cb0db6193472781a7105a1bcc06f854707821fc4118838f1c0d08fe10883ba84631934727882d07561bca108c3bd041f151c06f8cfa841b114c21e8764834f393c32682cb0de620b42a380df07520f043f84191859a0b2c1898dfe82c7123c118412189de13cc0ed4051828e11fc54b80111e9101361ca8ed5201901262bb8dee806f1234090403386c60e22013c03905b9000601980010cd200dc01980010cd2009c2608cd2804f00cc0248c79004e058c000866909563cf40f984a9009a146c02882430ddd012601980010cd2012466584c1092501260198cc7004e000479e820f19aa12a40248c0d07520ffc20683bf1f9a058c33485e10972134c34c8cd282c700cc66380010cd2009c79e816318f2083c66a85b5006d058e2dd80378976332a019c027000212a4352828d04f6058c2ef8001095200cc2f182110b6615ec0138f3d041e19a419782e1032200dc106419180020cbc10885b30322177c2f08617034d0846108800106c600da108c211004e000479e8033041e1a94146827b047e3f3c1b281ca847f09ec2ef85e1051215c417089e313d627a45ab843b08a61b6c5de885e846b0f3461a4211800212a401386a5051a09ec0b1c72f02c508366408c7d098214cc64141a78b7633e20c8c033004e000479e81a70ae2177c2f08190834f009c0008f3d0066083c7e985e304f6177c1448fcd1f9e23bc198832f06460d941b185b3171a337c6568ce316be2e3a0c8c61719d900ce01380010d4a0644254804907fe10341df8fcf06ca0d8c01941918002009c352828d04f606447e78365042106761db8c228323009c0008f3d04f60a247d240ab87b216aa019c28d04f6072a000c19d032200040558cb10976000401985e50bc214d42938cb8815702ac0ce88e719ea064429a8032833b064429c803280cf04746044033800206746448cb500ce32c422e80270cda2ee401980671962121c02685df0bc200dc1a58b371d321bb40668be50e32317412085b30c2e330a033c0270cda2ee4251806701a22e120cec02701560674678866d178603440d38b90833b17942f08329033907fe7ac8bf2834f0cac555419d859a1794208828f080e0ffc0a285a1094619e20c8c5e50bbe06740d38001195202ac0c841a783fe333a0c8c53919950486019897a806f17942ef81fe805b14e460b4001804e00b401b84af00023f4c0c885b30242073c2e18c1c8243000425385e30bbe00b40138fd31d9e160c10782f1009a1794203840d028a31cc09083d9184a0f34370879318b205e6264847e8243000425380271fa605140268235180a045c178833b1702015c7da836f0c69000601b84af005a08d4178804d004e178c1ff85df0bc210340a283bb068e00045c98c9f09a21bac3778ef90d120edc612812107523014089833b17020cd45e781f3041a0f1c639836f047e118c56f4121993e10341ff83bb009a009c13d828913720cec0898c050236069c6394001805a10341ff83bb006e12bc11a82f1009a009c3e8800102f226e419d812104ce0bfc2da86eb039e3be41db811b17f1099e2578c190d2a1a5c77c83b7023630ca0bcc3a5074e2e740908c18800300dc01687d1095e013400083a5074e32145ce8c190b76044c7768c330dd63be41db4001806e0d1c016840d07fe0eec257823505e20134013827b0bbe0a244dc878f13b60cec01f8001022608640b689a3094605e46428703183105e625782c505fe16d42a586ed0dd6073c30c8e99096a305a000c5e113ba177c4ed84af05e21764203840d07b2275c1e683cb0792308c6198b630b763a8400086ed17d63a6416b8427068619dc38d8e72806f00b411a82f1009a009c20383ff081a32540bc83bb19ee0e944dc833b006e099c08983d9185a0f344eb426798fa33dc13d82891826069e10c81fb1345))))) (q (q (q (ReplayFast.packedGroup 6 0xb360608f28859710ec22942318c22310a0ccc5210d6902be30a8b7a811f0af40d6400380061e0a028c6b307c618aa001c0030f41004620f873a8007001402880030c22004420f823080230014008838908a5004600286d90e2e0064010801f018207640bd80ae8007000c0088fdf000a11dc238846900320b3c00f8511011e1384043838d01a61f1c3de83e901822e2a047c08f0331014600c8261055e008400f8050843b18fc74940519fd209dc83e400380061eac16682cb00a10666001821c815f1f3c81a87a680230cdc1be847708d2144c0088199015e008430882f11c6a1f3c29087b485e314e423b84690a2602bc71980210a6e38ea0ccc0af08ee11a428980210332099e71d85371c6502be13380af0b920f0a057c26708ee11a4289861500230044165801f1c7a02bc17887b0878711dc2348513033238f21d0c001188e30ec1d28c5286fb000c3d543618c5617ba16ec28d05b90d3e15485dc865310e4227419983321f2a186c6110bd50c1656d86da85bb00040e3420d854240c20b7c16f06c100861a7800508ee11c400c801f06fa00842958e610e8a1784106875505ba1cac06080bb060a1d643088d8d17ea0f8c731844b0e990c1610682b508f604fc39a82a705361cfc12785a3060a0afa16ec755000a11a423d836906ce10c421687490af633741f48e430e6a0aec7374021800a107c01082dd1cc2206c22b86d91c9a3a7c002881b0872083428d801908f6007c18680c1017633bc1c38b1306520f341e383051b190b76002841f06fa0d3c28d829d1cc20ac430885fd09f20b7422986df0dee14ec26682bf071e048c83d4389800a10ec21e877e86fb0e341a7436f80020a3413d81c6869f39841068267069d0d9614e8e4a869f0014730820d0bc2000c3fc834f0e8200843fd861119ae38c473183e9085e1fc21a7c005041a000c3fc844b0c161fd41a6c3e31c61099e16682cb04cd0cde23b8469059e0b2c7ef837306ea10c42884267867211c423482cd0596099c19b430f85320c3a1a3c3db20a6404a106c61304ca0ac4106829d057d083610680030ff6023c3cd43318e7600843ef432f8d5e1b7a194c8270b461fba186c30d0e550c3e12d82be861b00843bd430b80023d2217fd0130d820eba17ac29904850bc6707834f1ad5090e0f282450431083610680210ea10836178861308d2004412181f3041a023c0b68265052a0cc401087af0e6a13e44e342f186621074010875d0e56114c15586d91c9a317c3a2420d80060832121c02104ca0bc4121841d0e561cec39a82af172e1d7430982be85e30a6439e42df8532096c15882be85af1b6c7278bdc85a315c4607419f833e05b2118c72b0eba031c3a2421d8ff608360108740834f160c2eb419989fe1ec20c8c2af1e01000e001830908e211a40c8819917d20b6c168419980060c2c5f4821c832306441848019002202240c881230006069c106800303220b3416582311c0a0c5c08b811d1c4e36a46cb819f03320e9c70889e505ae07dc5e3822307d61b2a118c2cd05960c2c1888e17022e04740cc8da71b2a396c4f2420d859a0b2c6e841a780060f841f283c7046220ac106882f0042069a16bc2cd0596208c026882485a30b341658dff06223822001c2d705962fa4168830908e211a427082cb05ae2fa400182d085b7172427042d7859a2fa470e42d19c0e0c3471542c191b21c4a0c8c309071e0642147cb3f06260c7418c8e0284e3112c20a423f86160c44697420d8ad208fa0c8c191041908fe16582d1106508c6410882507ba208a108c3171a6d083669d82cd0596381c1878e1c834f0f843a8402f887a0a9c54f4021804200bc0d38211041a087616682cb1bfe0c5c70f830908e211a400184e0841b00840c882cb061211a418583111c1206840cf81991bce06346ea8063041a382c0018ef2841b3f0433786650a6a1fcc3898631029e20b20c8c191059a0b2c1064211843a00bc0d3821100420b3470e830f1a760c34715819f031a00e40d08ded03320b2c387828f0b66173c08b8c6e84230b2c22a86db0c9a393c118821116d61fcc04d832e843b0b2c0178e06834f00841848019002202240178021059a0b2c0d38d3b041b34ac1858d32834f00bc0108797034e1b6c22a8191863206420d3c2cb0c9a393c0d38b6b0fe6026c27c83750f19069e01082cb04220644703414384922cba0a0c141028609c2017cbe9004300bc01088231cf6090a05cc3a10d1d00de05d8af8804300dc017842d004100de16582d1047d00be21582f1041a069c01782c105961b6436d8e9f0c9a393c118882d16d61bcc3f980df013600dc2a384f90d2e1a7c7cb8727101a13ec04e84390f7a0b7c05c854b0fce08743c840b98922189430c8ecb0a3e02e417a8386841b00bc10686db042319347278b6b069e1fca106c42b05e1069e21582db005e0b2c36d82310651008601080190022007c3278802805f0b5c14b842b0042006400882cb003e069c017820d0db60d1c40988030686157c0508ff0805f069c01782ff1045069e01782d7034e10ac16882110de61c4c31886b1105a037c6b68823068f0cc42294211834e00bc16b85470422023c3c84211885a1562047c2cd0596137c028c087067500be16b842b024e176c16782cb1cf608441a582430662114c36c86db0c9a393c4168b6b0de6) (q (ReplayFast.packedGroup 6 0x1840008057035209ec1ff85df0512103405580c3042e017c19a83bb00c625e202fc11500022e746298c6d0056017c12040c3806a1334030800100ae06a42a385e11386177c4e0827b137a107406185e912f213e416e40c388763a92055c5e10bbe014c2d98616811712c4620406b880e178420680aa80af00d40308053011601041418289022e08dc00084cd034a101c20680c300ae0f64035808880af0a240208283046e178c1ff85e1081a16c4231805681170184141828900a6045c11b808b0187101c2f0840d0b8602ae1bd80aa811701841418289006a045c11b8001099a069413d83ff0bbe103410b83bb011626a419a8c8518da088c619408b806a0fb42db81ff023501ee63d81f919d101a665e81f918e9015e6e68fae806b00d402b85df0bc6014c030807b011600042f2828d04f603ac034814f0936125c0e3840d07fe0eec00085df02c6030c0b78c4718a630ec18c8334818710341ff83bb0bbe3214061833482df25e44ba81f9193e0c64674416380022df45ba90791739053e2f185e500d2053c23984e4829f000c2f185e500d2372c510847f097e053c031828d050612fc0eb85e30bca01a44b9414f851a0a0c6e581d70bbe178c03d808b0002178410f8055190631446738d051fc63272034c003158e01a2075c5df0b8a014a061cc7b18e60c645be407b800600042f285e304f60a2410b8b2d0b9e01ec23f84bf034613a203dc47309cd015e01a806100a60a0c1448117023a01ec01d8e6b046e015a045c5cf1ff101ee000828900c209ec10a80530bca0a3420883ff0bbe178420681c5018601ec0458bd7077a03ac24c813d140e283416a8c91193e0ea4602413d800204f2075c5df0bca030c075413d827a30dc62981fb17f903ae2ef85e300020a2413d8215081a0ffc1de858301d60e8409e8a07142a0b5427f8c98827b3bfc0fc81fd180103ae00185e50bc61ee40cd40c3892e1442045c3ff081a1044146827b000207141448061042a014c2ef85e100f62f5c51f8a0910d60ef473d8a3680f70de424d80411f5e108c1df406989aa3e0202bc5c9078500d60308053000209ec1448c7d00ae030c83781a500d2058c0b78215000600046258c13006a0a3413d8289081a045c0418c2d01ba337c06a802300f607140a78a070cce190c07583e7142101ee0458cdf18260004625813d01222fb402c8f35192a05d403d416f823a015a0b1c0570002312c0bb8c7c8187015c0008c4b18fa058c64a80c302de05dc4cf416f82de015a0b1c00118fa09ec14481731a0e058a0b9c001189607e40fb8cf70dce304a061c0c302e632c2061c0570002312c63e816f018605de0fb817682df000413d82891751030e2f182830bc20a240b18f590da6131c11b85a90b86337c64a83ff081a33dc1dd83a51345015e0008c4b18fa09ec1448b91035a00ac02b821719ee07e47d6899f0cc614bc06181631eb205ba0b1c06312e9030e5c88c65032e3d8c6584057834200045c881ad1962065402b87890186000c0008c4b005617942f184c908fe127c0b18cf081870a341418c650b862e7c26080c283432e447ac819798ca0004625802b18fa178c14185e105121b4c2638c2d046e088c2d485b30b863f9467b4155894a05e208dc5370a72339c67e83170ebe327208ac00109121214629407d97120c74663407b87fe103472a406380020a3413d81c50d8e0b72030c2bd00a5015654c8a9280a701ec67c83890b9a015403d8cf900a6330c1c48ced06262e840d084e880ab01ec67c838900c20f1c2e6806300aa31c2031c38900f633e403085cd00c6342425c83c70bc617842d340638a3605c40298cc3051a0a0c2f081d71621018603d8cf900a6330c1c4807d00c6342425980610d52191c11e8407081a1b341ec40619bba0be463880610d9a30d2031c00300f633e40298cc30712000462a85e50bc6177c25c80630f1227047a2847f1a1a120424d8ca5022a1a8c6ee8c7108b608aa08ac0391d321994013855302a901f603d8cf900a6330c1c489bb00c7065c63884b700c626fa03dc053198633b418883890bc201f41158c7100f616ac110822d046a2a5203dc053198633b4188800118aa0e24203840d078e0f646ee811b00f600ac5d0407d862212bc0008c55091216cc2e384d11a1a1bb437586651df2084c1db8c1d022a30d203dc00118aa1a8c33283b480bf29e43784053871208e42f185e1098e1b4c61a805319f201ec11583c30b4e31c41e3805f00fa0f2c12983248797088467683890002315465284950c8a047c60e407d80a633e467684c70cea17942f1806b152e2e8424d83191949014e26380531a3e2e82029c6d3186a0e24676800118aa00ac029831d00fa18d429783cb0b6608ac1bd8c71044226021e5cced0da630d40008c5500560c74029807d1e961bc424482411eb231c21e4c5b30dd10f0e2f185e11f190e2613d8283057d0df600181cb038e024475d406d83662e0c15982911766013c03684f90042071a1b2c003056606cc0f286a119fe04b414585550046279c8364355850a09dc10a433195860d542ff42cd8006128c842402180060dfc0a9401f8006166c62d401984d204d2008c6150bd5000e00180210032007c1668787000a098419880110ec61f845e587d286630ac41b28330866f0ac41b242f1855e3a0a167c3e920b1) (ReplayFast.packedGroup 6 0x173c10b40a7801e09ec2ef814b028a096410a80f51255005e007827b0bbe029c0a981fb048a005a0fdc7990296051410b82150a8e037c67d872c82a7003c053825b03fa1e12053c25720dd005e2f0847308fa16a2007c1490296003c14e821e801f029c0a4801702960ae400740a784461f24398842b05321e940a282bb0f82075436d84570f6500760a3814503f5003e1488153001e007405342238292052c10fc291001e005c00e80a702a5081e0a4814b05362d1c59e829083ab393c32682950cb640aa0b3c00f003a029c2f58f9e82cb1f143d2854f0f91057e041815b034505562bb8f70822b329c68a80d11a9901a605088788097012c14581fd055e33fc0d98299050e155403d82bf00d2086410a814506ca16ba089c3e905ed012e0fe82af19fe06cc72c86a102ca026c0af811312a62ddc2ba8167008a01ec28d811502aa0bb402588630096075420e81db9182031c42641d5869e2e5c41f404b883e012c21d85dd08a609a4182404b883e076c36d81d500962c620edc453087a115c4aa41d58db21b6c726804b12e233bc5a04155836607f43508165055e39640898b7712a601141034113855e0a6415f806902ca070c10d81b3180e127c0fe806702aa044c78d41558122070c10d849f0be606cc27785d512d60552033c1db00ce0752103cf1d00263efa0ffc50d0c2d059615781fd1cb20a640d982bf1eee399415784ad05e213245a441139e5201bc1784069836607f414c82af00d23334145829080d307f41578cff03660a6415f804300f6044c4a9816702b201a42e4870c80d30abc0d9811312a60a640fe8207052201a40ff8c9702ca2eb442e41ff80e201dc0ea41658366044c4a98299055e07f4103829100d210040b2841306e2325c0b38043067a03d47d74165855e06cc0898953053207f41038291025a0592089c1fd09f2013c35082af0366044c231850b1ea207540ff80130d39084e11f8d2883ff044c24b811d1805044e15781fd09f2013c0d9804319fe01ec27784c1022507f61578299057e0a242ef85e3051a17940008027042e08540fe82dd038a127c0ff857b1586173c287836b067d07fe14c828900020abc10b82bf0bbe17842b8861683fb0a2414c8001042e151c10a85df0bc20abc15f8617084615bc0fe80010bca178c0d2906f02fe00ca0fec0df0bbe261467d885083f706943c040138026002405441f987be32fa0fbc2d10afe33820e8c1931eb9073e0dd8d7e8353126474e41a1886e058a0cfc59f0b3200ca0cec43b083218ac5ee419b87b60e4c22786bf075d065e0d981d51cde0b340e241958c9a393c532418f88a60cbc1a8418b8c9a393c4168e5f0bd905e621280e705fd05de0428081004505d6151853f0ace3a6c2818032806b130474d84ef006905ce038830082df0dd45e9818c82c71064228408d905a02345b5400380062c6a0aac00313a1054600185fa829f000c568413d8006157208dc00318b50456001818a8227000c65540eb8006326a061c003198902ae0018c4e80fb000c650407b80062dca03ac003046501a6001837e80cf000c84240638006162a030c0031d61017e001905a80bb000c78c405780063c32029c0031dcd00d60018edc8067000c23f40238006008a016c03f033d00ae20e843b06c1009e0158f59000600b401380330056051c01a80610002179420885e3080e0ffc206806300a630f4257805700ba132423f86d5090204f479b86eb1df20edc5e78c1f02262dd202ec003005600b4029840d0822000420383ff187a015c03080270066051c2f285e304f60a24264847f0daa128410b8ad707b2063c5fd8a0680af00041e383cd00ba307a029c0030056009c0a385e50bc60554001802b004e051c2f285e300a612840bc405380c200d4244802b00c600b4019805300d204f42578f370dd61bc477c8f4b076e015c0888c2280af07e45f88c3302262e72029c001051209ec030821700660b74503402d804e00cc015803500c200046238c7b0912015c65680631e6e1bb43328eef18221b9c03d8150804f00cc0158035004e32447ac8001188e122465680630059009e019802b006a0184029805700be1224031802718e632242578f370dda1bac37886651df23d2c77783b717e2301461281131701009e031802718ea12bc24487d11e6e073c5be86eb1802044c77c819c80c7178c20385e1081a0f22013c5e3080e178420685bb1fc6009c03387d100c632f2033c489170a00b679b86ed0cca01d2013c0270059018e2e186e8805b3db403340279eda3f8c2dd84890bc6177c5f78f3703e61bb474c8027073e047460c8583093e00b202fc0010822101c1ff840d187630f42578001186e16ec3e881cf16ea04745fe40579eb200aa019c02b006a00cc01a802b00ae3d642668cad07661a1a02bc31d06223d645c28ca90ebe2e9a019cf5907d900ae01a84cd00c20004146827b0512015c0d4805f00fa018c055802b01d62dd45c68b9d062e2e0425286e70066074410a80c316d903ae000828d04f60a2418e831b188e33a464884a50dce00cc0e882151822030e0e681f712e902ae63d831d16f9018e5bc831d18c500ae000828904f6151c10b84cd03520a0c0158b75171a07e41888b850da608dc5b88223133900ae000831d062a311c656802b1f5a198c369852f0c7230aa02fc035099a))) (q (q (ReplayFast.packedGroup 6 0x151c1bb43658c9a32ba18cc31912310c8e1918904811b178c769400f801e0232003c00f000d0d86007862686a3003c230432f801e188a191ca5f006e291218dc4cf0b810c6605d8aa8862f026c06942c5858a233a186c29506050b264688b59058f107c5cb42c58d662252161ce790db509ce0f28bbc84df05ec46280b319a1096e1588e52848f3fdc7489036847b096c025421783ca091c224418f8c2a394a0abc259009500d636d864d0abd003e01a8005042e063c11e877904de09cc225800f0ece11540ab86da84e709bc0c7823d006a1de410b8005083e049c16482c70ee210dc1b2426f847a00d43bc818f000a09bc2c780c906c109be11e80350ef2063c002877706e20f8c217821f0ee108f62ed8035042e001420f81270ed610e4186418f806a0dfc3be41578d5a0c6a01ac03502ae176c1974157800a10f410b841f024e0c3201ac217000a107c01a8351058a33aa01ac26f02ae0e542178317031e112c161906704e600d42cf823c84e7112c13982790c1a41940cf42c388960e5421785df0bee3a6c2b9827304f2067c27a860c831f055c18b842f04de001421e837f063220d41f587fd0586037c67288092082001427c818e8587085c1bf86cf0fd60a4c2178005083e049c16182c9058e04cc325868f1946306c1dc8a62863303240ab431786fe185418b861110690c5e1378157062e10bc002843d07d6087c217837f042e001420f87fd08a61b6c326813301be33942af8808862f10bc1bf8217052618440aa87ea82af055c162c37f0c220c5a0abc005042e107c0ab8ceb06a1055e002843d042e107c093830d05860b146518cc119b20c8c0ab8319054617ac2fc84a505cd0c6600287bb07ce1ea218bc317103909be002831904de0c5c1bd43818ad60e0a137c005087a09bc372838a84df03241c08005087a085c20f812705920b1c330838b0db21a3c137813b017620521c5c217000a0e2620f845287070a841214317842e001420f8127062d0e0610b8005083e049c18c83e3062e203a18cc005087a0dfc10b841f06a211441c086d9063220a21c0c61119d50dfe002843b042e107c16482c720c231da0a8c29d02a10df62b882f486c7164c2c480328633110c18c435f885e17dc18ec5070a0202aa18cc2c9058a1b0c1e7423d8bc218341408273047a10542788e9a842f1d3c18e8419083a1d1c3ab80c90ea60c7410b841d0eae0f8c3a583ef082e087c394875b05560c6218ec743063a115c28d85210db21d6c39c8e9f056a0d7c059836286f7203c1ed880a861b114c18686da86f3182401a437186e21dba0c7c2c3058e106c0c7431d88ae1adc18e437187d21dda1b0c77107b61dba1a9c50d1cdd0cbe137832e86a30b241638129087a3bf218ec43906a1085e3a1874f042e0d8418e4351858a0b1c1c04319858a0b1c18c86070e3e18bc1c08742842f0d4c3a5874f05920b1c3ad844b0e5204a421e821706a21d5c1b2c61119d63bf21a8c75b06a61d2c22582170e9e1ca421e8350842f1d3c20b841d042e1d5a1b1cead0e650d8635b845486bf0b14163843907050d4e3a782c9058a235c74786dd08a90d462ed82c9058e04a477e40a7883a029c359433f885e085a18dc2c3058e02842148352862f0b2416282c7063602ec223826f062d0cd6267831e865f1de440c831b81760c6a192c64d19910c7622282c5058e14841c0431b858a0b1c223865d18bd0c662908742862f3f9c1fb4315854e040430d4287850e20f216dc2db06273a540fd431182b23d82165c42705950c3616382c90ced0c1e14b87ae8123074c0488cf282af0d8c56240398072055a182c2ad176605ec1428a3b03ad0c0622a8453087610f44b783e912b90b6e20d82ca801f0a74218800e829312ec16d400f801e052210bc00f042d087e007821e82ef003c0bb419f801e067a01ac00f006905d6007817485ff003c1be401f801e007a001c00f000505460078150829f003c0a7413d801e04f208dc00f023502ae00780aa847b003c11e4075801e01d2031c00f00c50186007806080bf003c02f42f9801e1b52029c00f00a500ce00780328047003c0114157871612540ab42f7883a0fac21c862b0d650a0614084090c190b7620e845685ab0e5426c83d8859b2cd42af88de857717cc18342b983d6410a144c45b0ad907060e081bd045d0a1e4268bdd10890076153801c847f0c4c11f428380023d3a13dc29b1fd10126150804884a710c46af41df8932077a061c27f018500b624e802c84831414626423d8bbe3bd211ac29306bd08ce24b8650845b10fc685422b892e343a111c25f0fb1030e14680c2843f112c10bc29d0291059e20f841b10ae2c1c20f816710b2031c186886282cf107c42841498c2200d41184147a00e3b5c6a7414599c21a94168400f801e051c0b387dd0292051414d81c501362d1c27c8e6d0e6d07e62ef8398828f003c0a382f103f2178423c4207856a0a420fcc2af040d059e2ef800f040e0adc0b381f883fb106422941fb8526157a0fcc149028a0a740e2800e82f30f845d24165872605e20a9c0df2009052e07a8214814f3a446a1401d820207e200bcaf91d7240fa007c00f055e1e7a007c01708d611f400785df003a15f40b285e10c2e343200ec01d04c61e0200ec00f003a009c26f8780802f003c13d814b028a005c053825b057e) (ReplayFast.packedGroup 6 0x1dc5fd40a1a0e21c2405486810521025615781b305363a2c22f80778242143a032c29b014201dc23380651e12025405f846488cf172423380770106028403f83bb020e0e74131858f023a03740f58f2b034a070c296838f04cf099c29a85391c69119e03b811d00ee020c050807f0776041c1ce829b01ba0a140e5846588be11662828362888735f46b98c411af503366ba80cd1aa901de06280a10b9201da1dcc41d083e222a03bc263004e0a6c60181ad035641c40ae8459014606f40b88125056e0e0c1dd80f7030201dc806840908850e0e095866a81431724062826307221194050811d0b2e170c5ad8f6081430adc1c8846500fe098c14d811d014205644d7821503ca3caa050c39108ca0a6c131811d20e20ba4013861501421c244fe801b036a0ee414840a18142118c0ae85971f4d02862e18363036e072c294844508220f9c1c18a91014221fa232c2630356045400985971e55069e6df81a688c3118468c80d11aa1118606780cd1a2504261318cb309be3d84253836280af0abc14d8f29032204247408e7f117a015a084c2af03663efc79480150211117e0e584a303891176134820488b70cec0d687ec88b30e3c08a444f811a0f52224c0bb1561111e20e841b15450e6e1cd88311bea00ca222ce2d0a6e38aa221c3630cfe37d2018c297006110ce2c9843280631c6c018872082ab10bc0aa443f836e00ca219c20116f510ae29682408853131c25d833c824f182409343c98af20f221fbc3f708a90d0e59c9035160109ae44483e91105067e0cf83e707d6231a0cfc8a907d222aa093c241033d02e606f8e968163107c09384390abe02841a18d2d04d602e405842c19fea0fa4160420f8f86083c74b43f788ae0fdc229442791aa0722212cd25019e35f2211caf1169e404c46f442195de2d3480988dc882f138424e81a2882b011478e4413825620121b3c3670829104655b8a9d0c9e220a1ddc3bb0146008a0e6cfcd204a0732103c5e10366081a206c5990bc210340f88df5033d1036231846708ca07c47784407872238c21ffc43d12350fde21e865307d225321fac11d1ba50fbe6a080c5019e362a1f6caaf0176247a1efc15d00650f7627b803287ab142c282803287770eec01143cf831201e21d7c54d075d015629680551c7d026602e809887971624100435986b204521e4c2e311d10eee02e83488773165c33f43ab9eb23f647414171821605c21bdc2ab16290c660d981c4858b09f4821425585ae114a110c395085a2dfa0b8c1070045040e15688488097001c07d85eb053a012c0b883ab055e09ec0ab824f020505c600380fb0bd60ac40d7817104f60964127885b135a271447689a5139e0a9c14985be82e3001c07d85eb071a0c62025c00701f60a743ca800701f6012c48c85eb04aa26dc560404b800e03ec14e825a800f001c52c800701f61844025841f14be26dc482404b8c22234c42380c71175001e07d86150c220adc15e80070366012c0b88ae312be2d545a888cd052618fc348864b161a07ec4a28b3b164905c602581b30c2a184414e810302e20884112c2ed16763a8c49b4221883e32ec22986d90db619341108bd112520b6c4a14221965207ec57341718366184442388d306f6251459d8254820732ec0d98103083e05c42868e6f0136114c20f86d90db61c5c32683c9026a18fc1498ae682e3107c65d84530db20b1438b8943177e2ca2081c847119e227c4698895054e40d411d81e3196e1c740b88224800f03ec30a8611157632ec1dc8885083e0f2c48c822108a6107c36c86db1c9a19341dd80b7016a1f5c5608a771fb634d406a810301ca001a1e5cabb19760f3a1dcc3cb0a1a2aec65d8fd11232221420f845307721b645e88b2a879f3a4c38b8ac1206a2a1a1e5cabb075732ec12a89190756114a162c6d90db61c5c32681fb058a2b9a1aac3552022086a18cc319018a362a1e4c93512c90f0e6b380cd1b090eee57c8ac0877311541d5c6d917a22b021c1cd691ac60eac6a940eb830e03aa172c56700e90b261f48a4e858b40d456742758c1e16340ba40078b0a001a12ac41f083622ca100c5090a0600ca07dc0fb14ba03ec5a98abf02ae2b94157829b13c20984783896311a20b2421e841f0526114c36c86db1c9a19341378135161e0334153813a82133a040f840fb81f6080452c40fb840227ec07d887112fe1074162810904ea2414172813f16260a9c07c8255143d0b1648283b714bd080616288cd1576055c57181b3055e0a5c14d89df12be25443278b55164a17840848bc509d62d44733854f0e221c4c33e863116d6026c74580e9038a1414148814d00660784046820104762c32162c3b902ae0a6c1c182c48773107414d88851232264c1db843d1582114c08486db157a393c13686b302b229da1dbc43d083a31fc5b580cd0c650b2e4c58e9505950ed614981348767184c72943a180263c6a1ccc4f907f50e2e7f68f8885cb241405d8a4481fb0b941e040fb81f610f448240fb883a241422988710db60a5c52d864d1c9e17b412386b30f7e20b42a38a0f01be0bd450f82a7005e03ec07e800f027d0b1620e82c51cf21b6c16e8453087a253a162c41d108e2acc16243518c3e0d421c1c41d04ca0a6c13d861319760dec1bfce7918ed0dee4238b9711a50dde22b865719dd0dc6379809b01be)) (q (ReplayFast.packedGroup 6 0x16742d28201021217fc11781b700a5004e1ca804700860ef2001c001057a00fc001810b056e0a6c1c681150e1200ec2ef8611085e01947c38013011e006c0da815903860a447ea85fe80cb10bc1ca83bf077a019419e84d71f8901963248f5b035500ee1ca86170bc2112c02681ab034613740ac81bd052207b406c900d1eb640e41e04003857a00fc1c880910229000607b80010006043404180648007000407b81390b4614b4120859d0b4a00cc26e80dc800300040438138800303dc01d82b7057a00fc09c8107024a037c000861105da10c4286852d0482241c60184d70005000601f829b11920fdc36c86db1c9a19340a78b8b18ce00020a7c8c904d604cc416826912d2317c557410b8012056c04741078216041c047815b077504e61c7803a826b222c359887a82430a1c5b583b5125d03de1c6803a811f023c0d184d71d6903760ae808e819b19240af40918026009c0c9846f09760adc14d9071011e300c38480a9037a006c439406785fa01e2032c07f0241000652880a302e2049400087e302b2300c0d48b6e80770adc15e803f053600ec0328067014a028c04381710122033406bc2fd030201e2066c091010e028c0528171024a0eec0a7812b01ae168c6fa82370c2e10a42ce85df086200cc19881c109ba116a048c087014602940b8812500020bf43f1833908523d940ac8ac304820be45b74001814a0eec79581a3000206f41c140678076021c08a40658076021c01d82bd007e04544d3809b00ca22c41fb86d90db63934326826b026a04c4134829301be049407c810d0c92259c487843d0271019619c833d008e1374177403b857a00fc0328067012200ec03f8117023a0eec1ce8afb208607ac7f783d90896185c48382ec81230a6c7f7808300fe045c08e83bb073a410c1ec828507f210140e6837280ef0bb430b4067807e04544d3809b014a028c0cf841f02e20fdc09286db01be3dca032c03f05360244032806700761c2415b829b13fa06d4049808d0b46169430b852d04023c8c27b83de80cf168c2ce85a50c2e08040e481cb02ba10fa032c09100fe024415e8027056e00fc14d8065007627f4384801b036a04741488f2b0cfe05641aa89af04563a7410d4065807e0af404883c700ca118c17383c3022e047445883f7019a1b642cf84bb0e2e3cac2558443135e015482a806700ed0196074803f057a02447b282b705363ad403282e9022e047406e82bb046613842228df302d903760e481cb02b20574142805d07360372032c15b00ca370c0e44091857a009c01f829b022a05d4009809101ee13e40e181bf009e08bc0d140918326069425f8091011d069625d81aa83273ad408441758c1214b20b6c0671569057e25e81088243047415c83ba8213105c0d540f78536043409280431f0e3c8c00d815901ed02564468b6b026a0a4c5784077868640a448b404d88963cac3248682807f0a6c01f87950099015e7458415038d0136026803f0536099415f827f0b1e14b42c9856702ea0ff404a855b0bea0f7202ac4491241013601f858f04ca013403b829b018a163c296825109be04240438241071a015a026c03f0536099402a82510b1e01dc1c780c50a5a048426d8363048204f403f8117023a2f5c761804c827b0e3c1f741218bae41c42c98289027a09041758057022e04747f7804c80af04540d580131e55015601f829b04ca163c128805502be01da02ac58f00ee00fc14d82650b1e14b4128812109b6015c1c7840708220f9c02a415f89be048618885d7034e129c7b040a18bc60f541b74095879617e2033c067074a0e9c08e8d9880cf383408e83a91b2501960ad81a4807f163c14d803f00ca06cc11e82af00ce0254050800b017e2edc73f816d095a071a05fc1b30536405c74540a180ce0a6c13184df09d6021c0d581d300ad0256033823d03660a6c04a83a11d16225c0e2409580ce137c05f80870002023a033c2af047a06cc2c7829b1e52064426285cb012a3a0473f852700ce065c2f281c7014a028c0b6817102fa021c0928383077502560c88f29098a172c157823d036618542c7829b012a004c7408e7f0a4e019c2f28bb1038e0114141830b17060282048c1c304cd01962c780650c2a01da044c1c503920a341ac836680cb00fc26f8263010e06b40ae81ab0b1e14b403285970c91019619e838d00af09041b1403f8b2e009c032809105360abc01f8057016608f40d986150b1e2c1c68184530db618741d580890cfe0a42044c12d081e102407483d9160e03e40b88b13008a23cc1368836807f06cc64b8089007e3e0a02bc59703220994157823d0366163c7df810b024a1f8c02b840905a9009632c8e4d0c9a393c36c80248123163c30a806500ef340c58388e308a61b644cd81dd131d0196013826300ca0abc03b80bf02420294051861d036601ec011809100fe17240d54121853613ac22c8e8a817f0abc11e81b304c6185414d80bf00263c74006907102be0bfc26d817b09f2143c027847503e222f205fc2af03660a6c74580e90632117c287829108ea13bc49b82f103e23f740c98107024901de15781b304c6009c14d8f29032213140be8077017e029405183bb02e20e0c0f7812507aa0ccc5fd40bf83660c640cb834902b607bc011407783662e0c0c882af047a098c01386150536025405084db0dea) (ReplayFast.packedGroup 6 0xa0205fc1eb01de406a05ac24503ca2cb47d540a9863a02a2059c3e5063502a6622835f0ae602aa03ac60f14c201d42c3811b039e00ca03ac46d00e902960f2814a807f183c01f40a181da03c4011403f84ea0fe48238523007d02662c48432812b0e4c1d74093852e062a047c08f1e71002e7948bb7001602fa047c173011d02465a2828f0425023e2618f5903b1003e06a800e811b0934041408b88764142044c24b04e5020e158826f1fd1019e0dc806681030a1413b821880ff3e5436c407997be244203bcbdf107d01c65ef893880df1854106406b84ae3fa2033c2b31e1d01965e5886c80c32f2c505405d8876415c30040578872293202acae9019222c2025c4391781011e48a85211241004e21b8012807f183c172403d81e603f201dc3db0341006e000804a802b0a5c0ca40138832066a001ce4f202a0d92000c001000600fc00d8013002a055c01d807100163c6c05f403b84f6046414d810302ae0abc0d9806b0c3a00ea00ac27b055e06cc14d8f290322131411480a102ae040c7df83c5002a00ee33f8e870521006e0008003071a09ec091801b00163c743b9401b871a00f2009c00300020a6c7834003818a006c009800100060a6c04280810246045c08e83bb058a0afa009c003008e000401f84e9071e048c0094003818a011c000801b0bd600fc14d84610eea026c05280a306b60da40818171071e062403383bb02560e7457d8003007603bc74b40478002006c01f8047018a0a6c13082bf0562021c2f584610eea026c1b589c702ba056401d8f2f0f85011e14d80010036098406282bf04fa09fc0c18047027900ee46483f70db200ec36d4047822e047403f90430775006e000801b207a03141c6804680a71aac190404d9a222a22023cd8b00aa3b7c48a8a9b00870aac20d89a080832ab405d891c8037031414d80010036048c020401b80020a6c081852d05620afc12c801a80830afc158852c807b00043ba401b80360a6c296838d056204541b6840c80730ab4046402d816e02d419740139c7237dc6e48996800300fc0008013005a06cc14d803905e201bc78d8e8b08be049c0ff4039807e0004009802d0166055c15781b30536146c0e986090c2e07fc2ef82ed16763a2c0e38547094e060c130809b014605340b88e811e361604038839507b225ac20484351e4a037c14881e100720fcc20f803d196e227446183850d721af433d8661040a09a409d403d9086213c1c286bb060900e622986d90db61c5c326867b060a04c4427889d08ba0ffa016cf29032213140ab81b3053600e430b8e7f03fe3a041768b3b1d16071c2c08b83030609840be80a303a201840b881248027000415781b3007e0a6c00d803d011a1694009802d0402168c30b4013807a00040c881851e520a6c00d81b3055e02340cb8b830b4a00fc00985270c2e39fc28181c7008a0c2a009c38d00023ca414d81b3007a2e0c1278157007e18441c580411d82004a020c03f007a1844000829b02ae06cc5c1838b071a093c83180139be6004a01ec001008200f400d8157055e06cc01f861703f2187433f404180023ca401e801b02ae0abc0d9803f0536185c0fc8e8103e20db40cb403d8002006c0ab81b305361844103803d005a0e8430e845f1fd607c201ec00100731824794402d83660a6c02b401b809e03a427c8bb0802727a442f864f1391000e2f08270800303140008027007a000c01f838d005a112c009832b022e020404283d9073a0eea009c027005a006c74b85a301de03cc08883bb05fa004a00dc02d089617844cb899107d22e2c1ad8369014a028c20983bb02e2168c17e83ce80070314001803d000200fc0428081023a009c4cb802d0c22006c1dd8e9715f626444c4851907d21544717401b8002009c01685e1007e265c0018117023a00f40408085056e0af4184829b008227f4384801b036a024c14880390976138c2d1822b0cfd00e622585e1078e37cc2d186091dca19fc22281f3041215d41f4818d057600e41d88dd51b2636946f3808b1c1101061e183e9022e04740408085057a112c3088991201a0cb419385991be6417c1fe804115f602640bb40419fda109a001c2bd000200fc21289a7132e16ec2dc80031f56126469f80cf1b1100f61c7803c807739343268e4f007500f601e8001007e13a4296844510aa107c016403d800200fc274898d132e0fac3048444807723240908095007600dc5b58aae805b263c4cd8bcb11c5009e20f8167106d000e69e80cf1b0d00060628003010e009c0018001072a00fc14d808300fe045c08e83bb1d560f4c57d904305c60a140f6838f0c22143429681c7005a099a01dc1351111009e0008027085e000c1ca803b010e04741de83bf0ae60baa01dc041007a0ef2013c003000200fc30b844b010e045c7f7900c8007000401f8003004e168c30b82ed0b4a10ac02940278002000c15e803f072a0adc14d8027022a03a41c787c305c235b41058df50076014c17d84d7067500ee07481150c2e112c0268089035605640ef4027814a028c0b8812500c2004c17e80cc8027403403c844b09923f1403b400380020af401f8003056e0a6c01385a30c2e0e3421785a30536045408680130e1214b406b812501de02a402e8093011a10a421782010bfe13dc0294027804e0e4408a85a30c2e10bc0098709085e)))) (q (q (ReplayFast.packedGroup 6 0x21da075c12714920ddc51140638db6115c480405981d60a9c013805880af015c1f4806281f30f6c1f18a5281d728741f48a2281872fdc46040c1944a33bc525402d805a06c205aca1d10d23fd4511400980120a6412c82af057e04747a6828503ca07a464b85d31e4a075a048c6f3107100be1538101062a0fc4544402781760ffa004c259001100861ed83e313b1002606085df0532008400480f500fa04e405a802706021b647268717177e04c2004c0c100420494048800902aa03e409c80b5004e0c0401786d9136a39347ed40b591d60fa44784091824a0a640f286051dd2043435280b51d520242060c29900420abc09a407381261b6a004c299001205ac13e81e700e501f60f2860500ce0282010c337004203d44c2885112fa0b044c14021804201f2039c009021e05ac4b580731f5101f614c898510a2260c160897d00fa03ec1ca80c1056a030c15f40c18af23c0c1e4838d1be501f61f1812c80430a642f081e50c0a019c05082431f6200842b1811b0462102403e402183ca181414c85e100ce02847d88ee9048604ec2b280c102360ad42f0802101d6076209dc0b50b46079430285e100ce028477486a5048626547538091867602444bc41399a0625f40b186d90e2e261c81a8976826b185c15f412d886e2c1c22886d91c9a238461c897680cf04b4033413191ea26d467789d482572c2c5ef8b4e824f107420f88da810b0214092412181f22e1a08bcbf7149904560d58862822310e4480410b869e1484480410982fe00ca061c59f056a18242cc80c2820f401436d4091968a0244147823f042103f63078b7a81ef184c03540c38186324a079cb6b14a9037614280dd0185032e18489d2815f0a140f4811b03ad01ae14c806a814b184436740998682409a026c04d20b2289204ac86910ea0b3c437408b94d621e4534811314ad018e1f58a2c80b329241f48a4280a70a5c21e8fcb1512114474a800e804b0a5c012404d94aa0fa45334031883a107c426402992120fa4481401d883e1064422400d8006243c21e887b083e114c006801d0db2393461c8a6d0b222f4453f401d8036000c4f7400d800629ec487843d13de006c1f1887b083e03dc36c86db0dbe393438b864d1c9e1aac61c8a6d049e353c53f833714fa11343278b6b105a3fd43f9854714e2026c06f8a7509f23e5c60582d314de133c06883208007000c02c8063009a00a420e80310532006c006801d00a6022452340538bce3b34155843b083a03cc542808b05a215c46178453060e177409f8b6b05a62a0436f853301960f84029401d8556107400e400d80360a6404a800d110607941114063809a00a4018843b083a0a6400d84530db21b6c38b8bdf1222022441d404d805200c4490843d083a006c22986d9020e393461c8a8e805300c4014841f009a26dc031409587b60dea031c43b123e1854057806f0ace026428189131782246403186d91f2a2442026c029083e00c44908acd0c2a02bc06485670132140c55c8ac100c60f6c5478101009900a6018888d107600a400d83db00f310641bd403180f223dc0188865087a179c20e8a0313f20b2c07a89f508a60df411080fd01f500c6432843d00622efc501407991ee01e420f8a03179627da03cc88d005210645e5888080b3000c30982de8053222c0648882803b0f6c58a400d911a3b3443e4003801a000c48e8259053222244ff801b087a107422986d90db639345de8c3903ca2a2a001c00d0052016400e801b083a350c36d82590532000c00d841d1a861b647268c390db6393c1f1887d1bde151c2f682690211007600d841d1a861b647268c390db6000412c8299003a393c7fa8bbd03ca2a1200ec41d1a861b6c34583e30532179c441801d012a079406f853c80b30034014843d04b20a6420e8059073e21943ce829708a61b6436d8e4d0c9a2ef40f289f1054e00bc007813a80b327e416088648053096414c841d11ee006c6a186db000620ea007c059001e04ca006c02900f22b2400683e300362802006c02900f2096414c84550db23934500801b18722a340f28999001a05640528ab680f301e4088810b11122b2c20f89b682170f8c0858155000e1b3a088c6110d9e042c55a83db003627fa085c3e307d2006c4fc401d803a221203cc11100f22224565841f06f501e60888079087a096408a841f08a21b647268717022e006c61c8d4f02162a3c0f2800d1335045e21e841f08a21b645e88a02822b22140a3888c82132fdc440407982220554084800106f6280a014c91f022a246421b883b083e247412c8d430db21b6c38b86c30c9a044449080d700f20a9413480490266245c06f83d105ea03e42b180291f3104560aa8917123a0444490843b206e1b6438b8e731229044612c833682172a3c0248ab88213107c20c8882803b220c00e887c820f1b6c36c829901122f4444640fd8db21c5c5ef89f081ef0f8c1948a7281e7111c21b84530db21b6c38b864d01e62f7c541898b151903ce566864f154901be218806e81e315140f840ef8de6219a076c6db007503a620e830708a613e436d832507f503760b08aea81b32dac3f9809b0731035e1f18b1480bb0f8c02e40d5883a107c44d40cf883e106c45a405794a60f9c51740138876015a006c159053e08545f380df0a8e004a004c00d0012043a066c40106f2) (q (ReplayFast.packedGroup 6 0x3c1c428403b80c6009421e8419000e219c5098113001a285401d8061142d00ee14e80070c223c1c4ba402580c600ec012804d0b1e03ec1ed8083012e21da026c43d08320134042825510ed009621e81290832001c43387a3142a0a5c2ed8303004a114c02d86db09f61934727808916d604cc077809f013a038c1d18efd00b2285c2c780fb18721644502405997962be41a280b706c100ee031843d083202cc02c804f0b1e21c401d86d90b22393408e40978526025a02cc063016610f40268059010b10645e5843d2026193436d8084809b1064003887920a20132059c615053a1e540064063800e23e420c88392026193403140af8b7a41aa04bc41901ce025a056c61101950296427819d109902864278077108d025e21e810708a1024631f8f0480e325bc0388960811715441d6408583fa290a041c2d7007502064ac80a7124d01fe053890880fb24e4359893a80f3041405f4075817a03fc579406f92460f84494406b883e106c4204067815a38c46b583e31da101961fd8eaa80bf21e420f80071482285c189845280a32ba421b88b700a222d202ac23b016501262a88048809f4144809404da026285a024c23b025d005e15883b2801f21a4017887480131b6422a400783e6003400780070192051402f80fb086e005c07a837d01ee015447d807f1219001e00b8839009a001c07d841f0012097400b800f1216242414b83e31a860a6415786db0c9a393c5de898b0bda17bc0f281e911fe151c27c88fb1ab241640b0890d015e31140844007883e013400b800f0d9e001c024890911f60f8c052905912190136007815500120134027861680af236c452802f11a1014e59883e3164d005e029800f00ae051402f80fb087a005c02ac0f50ae2114c22a805507c2302c4564017801e015c2b880f505ea014c0078057028a017c07d86d91c9a30e412f80f501ee005c513405f84be03d411081f709be021c09283d7071a0cf200bc2af05321c5c726863f002e05fc02f402f87c600ba02bc05700a610f40878452809f0194027851480af1b64726800904ba014c21e806700ae0a64041406780ce014c004800f00ae0ad436d8e4f0db2393412e8299009e03ec61c8a2510d21bcc5de87f30a8e07a427c8d59188a0584019817f015d013e2f080f5072a112c0328eab09f2013c1ae40678db23934004825d00a610f414c804d00ce020c30b406780a61b6c326804d0a2a1b647268009001e015c032800718722894434898b1435019612e80f50532167c02f80651ab208645b4816103d2046c1ee4065856a15e42b2811b0066075c7f984f702fa025a02fc0dd0aca020202bc6170099014e00780c90012003c0aa86cf000e10f402986d9200e114c20f887480a7003c12e8bbb04fa15dc07a80810092393461c80a50c7e289a014c93b12e22f7c4b1401d883a106452a400f80ae0074486800f00ea022a00ec057003a003c01480a1012100a621d8057120600744848029206e416436c88fb0d860924029806b1209014e159805311c1016620c806480af003c07e805f025a04c402f8057001e0a842ef8afb00b20794124860500fa019c08680850045016620f805900bd01a615580d680bf003c02f886f083201a403a80b480d3017c0078069011621e2034c07910dd017e007805f00ea10f420f84510db2185403780ad1ade2f440348a4080bf10f420f84510db21b0c007810b0222017c1248bd114ae297c035c1210011017e12c82af001201ac003805f005e289a088c00f021610f420f84510db2044412c82af0012017c51382a7022d0446159805317a2261a085c08b001d03f61578615061d028612f82a10bbe01f41c0405f8e2e393431f8017037206ec0bf817d00be0284040408b8c22013203ac2b50c1e097c2b58fbb00ea03f41fc860d1f66175a044c2970c9a393c7ab8132809b01ac004400f81162324007804d011202d421e84510db239342c780fb187203e62c888688113022c21e88c9001e114436d86d9009a03e408580fb02220a640448bd114d5044621e84510db2393461c837b144d042e07c808b087a232400784510db23934026859702162f2c6778a268217292c1db8a4c81f3003c02682b505320eca007c08b1192003c00480f901f60abc0298058801f022c464800f10de0f6c438858f016b019443c400f887a003c2c780fb07b6295414c8a4308a6009c36d82a701122872007c1f3001e29ac5e58a4a801f10f414b84530db21b6c726864d1c9e20b437983a90f6e295c7ed800f15f1022e46481110116240c1ed89050b1e165c4868091821623ea045c8390222232448582970532240c3b0864f08aa1b6436d87170c9a393c0448b6b105a02442f788fb013a0e8c245854909f6238407b890d05522d7480c851d06a24182029c17b028501364648111087a114436d8e4f009a21dc43788751fee09a45fb886c809b2324088843d08a21b6c14c800904ba01345338bbd03ca03aa026c8c9022210f422886db1c9e0024029808b042e416405a804c80a707cc08888c9087a114436c8e4d0db6393c004829904ba04d41538cef149610f422886db0252176c14b82470282014a09ac43d010602d45124111920620e44858909052e0444123412183ca04845d94131826203e452d413187c60b22096c86f07d221d208ec86919de21b2087c41d083e) (ReplayFast.packedGroup 6 0x9ec08c811f04720a6c08182b1035e005c00d800100820f8c1ed812700ce310c26085ad044e3cec2a083d31611019e007801b07b60f8c1f0811f086e100c22986d91c9a30e457a8d6d161101066d781011366029c4d8400380060a74020861104b50106020805f8036003a020c05f000618441c680c51b160d34020405f8006005630885eb0029016643081fb1395000e0078059001a000407d829b014e000c00b888880070a6c00b800101f610dc20e8013001a020c053829500060a6c48e8aa1156a114c02d86d90db613e4726864d18722dac0318a8b0136412417181cb036e02aa02cc00f000203ec21b888b123e107c22986d91c9a30e45468591001a107c02c8ab7018a0fb420f800d086e114c36d864d03f62a8c0018ac900c60f8c1c78d8480ab015409b4059886e0d1a02ac3cd070d013e1ed8164809b2f04492404b95a600bc572403b8876107c10e40358876107c048402d84f20332013c0db01e1000e0f98002803b0ad41374013a0a2262a007c013001e001c01a843d003a2f0436d864d0076262c013401d803a003c0098035087a0134003886b147e28243d6829700b6176c22984fb0db21b6c3268e4f076a34d43798e67013e027406f80e10a8e07d451e83c1005a09945e9805f0c26075201dc87703f6285201ac8391216193c47f4027861a219a009c01d085e003c0038027043e00d451c8871141e004c5224035803a009c30880c9001e0e340334027806a007421785e7001e012c21e805f055601340038089004e00ec436404d883e106c435404b803a003c06480350096107c21e805f00d20262025c875028e21e201ac00f000e23e441c88ff1202004e14980350095003e00a804f01f60164009800f083e0074003804d0b1e168c0758073041e1f0c74b8a15149628942a380df05260152039ca2b06ee2862027c059087a0054007841f003a10b4003807305c20e2436d864d1c9e01d4031804f1429018e1708d35076a037c04d80631816127c0324075803a003c00a8059087a01cc1c482e1009a107c21686d90db639343268e4f1872013c2c88a2480e7013400a8013001e107c0038a07145628c422b80a70db628bc32d82650c26273201bc2e1006d013602c80150026003c20f801d009a0b8421e841f08a610b436c86db1c9a1934727804f0165016600a8013001e107c00e842d121623f410782e101f610dc01bc45301d201ca00ac5e70026003c20f801d085a001c00a80370112016410f8611148a009c4fd82a70152287a02cc037087a107c02684530db21b6c726864d064602e469a404d94562f2c5194037883e001c47c8901120a23f41498457009a3a5a00ac29d003a0324009800f083e10b4003843708a61b6436d8e4d0e2e193400a8c39006e0cfc30884031d3601d41f1807f00b235b203fca19015227ca03acc39144602a44ff4037800e0074007841f0026032421b84530db21c5c36d864d002a0d2c1cf809907c6353c50b87cd149a28cc69a83b500ea0b8406f80e501c2026c04e836100ca0f0434f85f305b2385200ac42d11f2025447e8d35067e0b8406f8ec68027003c20f801d085a005403f803701f60e540428013087a168c07583eb08a21b6436d8e4d01260302009c41f002602641f584510db21b6c7268093016502665248bcb14d1021600388f91216240417b8908806f00dc03f8015003a10b410f80ad07d6296a01bc015010a003c20f843d08a61b647268037099e0fac00e8309071e0a7412980cb029238aa01bca49006e29a2042c309071e007414e825300fe00542168901120a242410f83eb099e38ac4868ef30e4501fe0078015003a10b400380b500fe05e436f86ab0db6393c32686d91d3e0f841848007071e026414b805b16d613e404d837502de0b4c11a808481330c241c783e1083e299c50a8099149501fe47c807f121502d600783e1002a007421680ad06120e3c0bc86df0d561b6c32686d91d3e1c5c1f0841f000e025405a8bcb028e292205aca17149a29a404cc3b501760bcc267809b045a026418f4095920206644864015803a0324007841f085a025407d858f0026114c36c86db1c9a0054059890a812b099400e800f02f21b6c32686d91c9a0f840648309083e10b4003838f019637b4309809501660a5c02d8b6b012613e404d90228167292c01b8a6a812b23e432d890a811328545058a0f1796087c50b40859416284c1798334801f001c433800f10ee021443a90450e261ac416e886c810b003c087886d10722f2c0138879054e03e2007c86d003a032441c842d018e21e410f861110e2003c054886480c7302c6b683970af9018616e88be80b338c463383f480ab08ec0f1820319dd013e06c8092809b054c36d402587d610dc3828054803b0094481843d000e2834026801d14aa114c14a830300b61b6436d8a3709f213ec4378a0d14aa393c3598a5304ca0a542f685470c9a176c3db865b01e604cc11a809b013e027407081f502de00b452b86131b720e3c68b81690bad00b6726812905562be4016868c809b0a740128903087a21bc20f845313f21b640268a570c223c1c4be404d804a2f44481403b85b628d2012c02500c610f420c803b009e114436d864d1c9e404c5ee885110ee0134432865f0129013e21e8419009e04b2026c29d087a106422886db0c9a404c43c861110ca))) (q (q (ReplayFast.packedGroup 6 0x8601d82db128d007e006870b0366212c4a28b971676033a00ec00d0006237420f829308a61b6c32683b50abe026c1a98b3280170f8c02f40098012002c0068003001e017c00081b3003a2e9436c8717003e0abc00a863f0051007e00e805f174a1b6438b8e4d001e00040018015163230e4014401d80be10dc006800f03660074157801f083a114436c87170c7e01da00ec05f086e000c45388df083a114436c8e4d00390056006801b05360b0c5d2400b801a0acc004800b0006003c02f824f03660a6c13d8015083e0a4c5d286db0c9a39e41da809b1d16008c01a82db00422522011c00d1d160acc13d8003059a0086033859503fd0056006800f00be10dc14d81b300f20acc00a801f083a0a54015845109f21b6474581c70e2e011451d807a803f213415580c2802b0034007824f04f6017c21b81b300f20acc00188df083a0a54053845111ba1b6c727802d0bde17b427c85471d1600f405180230b92061464b81148013005400f800d055e003c02f81b30012107c5d280350db21b6c38b864d17be0ed404d8e8b0a1a00fa004c00f000200340d982af0012003400187170c7e028200fc00d001e017c15181b30042107c00f4021801a003c0d9800100160054064824f04f60894007805f001a115436c8bd1109601ac010805c802b002c00a8031083e0034001800f00be2e9436d864d076a026c0648e8b0a1a07ec5998aff005e252a018c00d002a107c007805f054606cc00fcba50db619341da809b049e3a2c13d828b08be140c01c8033030e12b417840158016000c02f84550db2005472688a7003b30e44274015801a003c15180010006177c064824f003e01b42a18013a00624da005c00d0006002c464801d002610ec22886d90db61c5c32680150526017c1da9013013604ac007802b09f23a2a00ec00b1192004c21d84510db6193400a9013001a003c0d988c90876114436d82b3053600d473c895a802b004c00588c90876114436c801517a2211200ac00317a20292009c00b00260034001800f00be0a6c00a8ba505862d3a009c0031196237c041805e8017017c00583c70023000c007801105da41547db400b803a22c400580fb086e114436d86d9001603ec32680131c9e0034007829b17a20a1c73c82db002a2c82009c0030846020c009401d80be0074018800d001e06cc458843b08a21b64157863f0e2e2f7c0058003014200fe16d8932806322c400e843b08a21b6438b800f17a200c442282db128100c600680150d6a008628d8937106d0076458805f086e114436d864d00060074010894a803b22c402f843708a21b7431686db0d16193436c8e4d000630e400e88cb1172229c3858421011600c4457401d80be000c00e81fb164500c600680031196154400f8087015d00b600185e7001603ec21b830d1171004e00185e7001603ec21b841d1646004c465401f8006218a00ac0152025005e20e89470026212a006c05f007e10dc016801f002e01040188453001a247c41d86db060e193472784f91a6a0dc41da4041801e000c83a883b123a107c023805c807f000c00b8920805b017c00b802d001a247c0418916805b005c00f800f05da151c0068917009e20ea010c1fb109d007e00b800d003e244c16d883a803f000c490401780be005c00f83b9136d007e0108017003e051c063800f20ea2ab2010c017018e26dc20c8aa6802f017c001801f00422ae40168acd0006003420e843d08a60a5436d864d00b613e4216888d16d6005c049402d800600b420f888c805b007c00180211572003421e84530db603243268acb07c60314007850d111a34d41da80df0136034c1e1835700c90086001800d087a106422986db0c9a404c446401f803e010c0638a9a803f003421e8003154a2f0436d864d03f6223200ec3db012d005e2058316802b1934076400b8002003a001c00f00060ac40008157002a184401681b303f20cdc01f81af049e002c2928eae802b003c14d801700060054007800101f610dc06a84530db21b6c726801d053639e441e8c39111e0234429401d801e000407d8437002a035422986d91c9a000c14d82b115da24bc0258103011a36dc005401583e6000c158801d053a184400a838d001e3c1c01f801b0016148c2928e3102a2008200ec01f15d2000c007829b0002006c21b8017004a1b6436d8e4d0c9a0104028830d109a007402b40418c9a10dc001800f053639e40fd8b31129200bc57e801d849e040c00e8058804b10dc229401f83e6000c007829b003610dc00b80410062114c36d86dd0c9a393c316801f00fa01a40538049004a21344ad8063127d01a64b68e791095007e0078003053601cc275801e8083000c007829b002e006c21b81f300820f841f183db024e01cc275801f08a61b6436d8e4d0c9a30e457a88a300c62c2200fc01f126d0106001800f0536005c020801b086e115436c86db1c9a30e40398bc509d6098400e8069001e006c22a86d91c9a30e436d864d000207cc0538b05114a107c04b8b0b00c6023c1c78af709c2133c38040738006003c02081f3056218240054069962e39e4451406783660a6c745828b089d002e0d9800a8083003c14d8003002e006c21b800103e60ac413d81af0246010401884530db6193403383e107c6255c49e80631095019e6a280d1076a20da020c00f0006) (ReplayFast.packedGroup 5 0x2c20f8009001a003c0098017172e24ba00bc0110016107c009800d001e0a6c0d9805f055e002406480170a1a39bc04d801907c62e5c4964019883e00240068ba5006a1b6c496864d0032035a00bc00900be003c00680130016107c0d982af004a00ec00f401380be10dc006800f03660004005841f002200240018af10192114c36c8e4d126230e456a801705da2cec2b08012802f0024001801115e224c4005805f086e107c004800308a61b6c3268ad90abe09a40648aef07c62fdc56e400b8022002444d80c91132002c22a86d90e2e0024001889d00be353c41e40118012003400b843b0022107400d8023003a00ac50640238036004400a800e8023005c004800d0036107c008801d141a2e5c49340118036107c00b843b08a20024006800f000206cc157803500460044497402380be002400fc6d90e2e1b6c32689250abe09a4220401d87b6017a00dc0170012224c004843b0832114c36c87171ce6224200bc00900062b8444e801715e2285c00d83db0029005e004800315c2003c00080110006002444e805f07b62e9436d86ad0c9a1b6456c80b115b9002600b801d001a003c02f8437003e107c004802305360dfc00682af083e10dc0008003004e114c36c86db0e2e193401483b5013616540334027858e0032011c009003e107c02f8437001e0074006802b083e003c00682db172e2522004c01f083e017c21b800f001a00ac0044021885a107c02f8437006d0026010801f0526107c004805f07c20f6c21b800d001e06cc00b801d00062d3c58f82e108a61b6c32683b51a6a026c06f8d6d1d9e103c157826505360a4401180268043007c149841f00be10dc007801d001a0084015c29b06fd008600190510599007e004801d003e076c20e805f086e114c36c871717a239cc421401f80be10dc006800f0366000c46f841d052a1ebc22982af053613e436c81cb109e230c7268e9f176e02ec28d8054802f0074004800d001e017c14d843707c60f84093801f004200ac00b837f163a018c3258bd112d9005e006800f0536007c010805f07c610dc000802d12a2005a016c2db00a500ae004805f07b60f8c007800d003a2d2c4a880808043017c1f18127086e003c006800306fe2d8200fc05f07c6003c006800311b62374030829b0db21b6c5e88068803b0a7400682af031e007c004805f07c610dc006800f00020a74001801d0056107c010850d1d16026c1da864b0e2e2f4403840218012017c1f1801f001e0a740068437003a00ac0d982af004100ae02f88a31d9a212a00fc00900be0f8c21b800d001e06cc000829d055e000c385801d003e008459d8dbb126d)) (q (ReplayFast.packedGroup 1 0x10dc0018013002a39e44a8806f0db6008402640138012003c0068003001610745cb883c8007017c21b800d001e0a6c005841d0012000c1bf889c8017) (ReplayFast.packedGroup 0 0x50002001c0ab800c8003002c0088009001a003c02f80010536))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25766 : (runProg 6 (evenMask 217) (s25766,get4 s25766 0) p25766).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1.H4 := by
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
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
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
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
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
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
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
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
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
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
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h24 h40 h56 h64 h76 h80 h96 h103 h108 h120 h123
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u76 Z809 76) 80) 96)
  have u78 := (R u96 (R u80 (R u76 Z815 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z822 76) 80) 96)
  have u88 := (R u24 Z1201 24)
  have u23 := (R u56 (R u24 (R u8 Z1211 8) 24) 56)
  have u22 := (R u56 (R u24 (R u8 Z1217 8) 24) 56)
  have u20 := (R u56 (R u24 (R u8 Z1220 8) 24) 56)
  have u32 := (R u56 (R u24 (R u8 Z1221 8) 24) 56)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s25766 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4596,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1329,(R (R Z5429 u22 22) u23 23),Z1329,Z1329⟩,⟨(R u109 Z2317 109),Z6192,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3232 u59 59) u64 64),(R Z7734 u108 108),(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨(R u76 Z176 76),(R (R (R Z5107 u23 23) u78 78) u103 103),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u93 Z1491 93),(R Z5522 u23 23),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2522,Z6516,Z2522,Z2522⟩,Z3572⟩,⟨⟨Z531,(R (R (R Z5214 u22 22) u79 79) u103 103),Z531,Z531⟩,⟨(R Z1813 u103 103),(R Z5680 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2768,Z6680,Z2768,Z2768⟩,Z3860⟩,⟨⟨Z970,(R (R (R Z5322 u20 20) u22 22) u112 112),Z970,Z970⟩,⟨(R Z1998 u40 40),Z5992,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2996,(R Z7127 u64 64),Z2996,Z2996⟩,(R (R Z4254 u20 20) u22 22)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4652,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1360,(R (R Z5449 u22 22) u112 112),Z1360,Z1360⟩,⟨(R u45 Z2334 45),Z6244,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3324,(R (R Z7775 u40 40) u64 64),Z3324,Z3324⟩⟩,⟨⟨(R u8 Z262 8),(R (R Z5133 u78 78) u112 112),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u93 Z1533 93),(R Z5556 u23 23),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2554 113),(R Z6566 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3642⟩,⟨⟨(R u76 Z605 76),(R (R Z5234 u23 23) u79 79),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R Z1844 u40 40),Z5800,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u56 Z2795 56),(R Z6805 u64 64),(R u56 Z2795 56),(R u56 Z2795 56)⟩,Z3885⟩,⟨⟨Z1035,(R Z5343 u20 20),Z1035,Z1035⟩,⟨Z2145,(R Z6028 u64 64),Z2145,Z2145⟩,⟨(R u123 Z3043 123),(R Z7319 u64 64),(R u123 Z3043 123),(R u123 Z3043 123)⟩,(R (R Z4316 u22 22) u23 23)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5064 u78 78) u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u32 32),(R Z5480 u22 22),(R (R (R Z1438 u12 12) u20 20) u32 32),(R (R (R Z1438 u12 12) u20 20) u32 32)⟩,⟨(R u45 Z2394 45),(R Z6370 u40 40),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3413,(R (R Z7816 u40 40) u64 64),Z3413,Z3413⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R (R Z5170 u78 78) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1659,(R Z5576 u23 23),Z1659,Z1659⟩,⟨(R u123 (R u113 Z2612 113) 123),(R Z6599 u64 64),(R u123 (R u113 Z2612 113) 123),(R u123 (R u113 Z2612 113) 123)⟩,Z3715⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5278 u79 79),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1871,(R Z5837 u103 103),Z1871,Z1871⟩,⟨(R u123 (R u113 Z2933 113) 123),(R (R Z6862 u40 40) u64 64),(R u123 (R u113 Z2933 113) 123),(R u123 (R u113 Z2933 113) 123)⟩,(R Z4152 u78 78)⟩,⟨⟨Z1138,(R Z5380 u20 20),Z1138,Z1138⟩,⟨(R Z2186 u108 108),Z6078,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R Z3077 u59 59) u64 64),(R Z7538 u64 64),(R (R Z3077 u59 59) u64 64),(R (R Z3077 u59 59) u64 64)⟩,(R (R Z4350 u22 22) u112 112)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5086 u20 20) u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u96 (R u76 Z1456 76) 96),(R (R Z5500 u22 22) u112 112),(R u96 (R u76 Z1456 76) 96),(R u96 (R u76 Z1456 76) 96)⟩,⟨(R u49 Z2505 49),(R Z6420 u40 40),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3467⟩,⟨⟨Z465,(R (R (R Z5193 u20 20) u22 22) u79 79),Z465,Z465⟩,⟨Z1749,Z5637,Z1749,Z1749⟩,⟨(R Z2675 u120 120),(R Z6634 u108 108),(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3762⟩,⟨⟨Z924,(R Z5300 u79 79),Z924,Z924⟩,⟨Z1961,Z5872,Z1961,Z1961⟩,⟨Z2978,(R Z6991 u64 64),Z2978,Z2978⟩,(R (R Z4193 u22 22) u79 79)⟩,⟨⟨Z1254,(R Z5406 u20 20),Z1254,Z1254⟩,⟨Z2247,Z6132,Z2247,Z2247⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7617 u64 64) u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩,(R Z4420 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4619,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1342,(R Z5434 u22 22),Z1342,Z1342⟩,⟨(R u109 Z2321 109),Z6200,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u123 Z3242 123),(R Z7742 u40 40),(R u123 Z3242 123),(R u123 Z3242 123)⟩⟩,⟨⟨(R Z190 u72 72),(R (R Z5112 u23 23) u78 78),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u93 Z1495 93),(R (R Z5527 u23 23) u112 112),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2526 49),Z6536,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3585⟩,⟨⟨(R u76 Z546 76),(R (R Z5219 u22 22) u79 79),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1818,Z5690,Z1818,Z1818⟩,⟨Z2778,(R Z6700 u64 64),Z2778,Z2778⟩,Z3868⟩,⟨⟨Z984,(R (R Z5327 u20 20) u23 23),Z984,Z984⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),(R Z6000 u40 40),(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨(R u123 Z3028 123),(R Z7149 u40 40),(R u123 Z3028 123),(R u123 Z3028 123)⟩,(R Z4274 u20 20)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4691,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1394,(R Z5464 u22 22),Z1394,Z1394⟩,⟨(R u45 Z2338 45),(R Z6264 u40 40),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3328,(R Z7795 u64 64),Z3328,Z3328⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z5150 u78 78),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u29 Z1566 29),(R (R Z5560 u23 23) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2558 113),(R Z6572 u40 40),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3651⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5241 u79 79),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1850,Z5806,Z1850,Z1850⟩,⟨(R Z2835 u120 120),Z6839,(R Z2835 u120 120),(R Z2835 u120 120)⟩,(R (R Z4123 u78 78) u79 79)⟩,⟨⟨Z1039,(R Z5353 u20 20),Z1039,Z1039⟩,⟨Z2152,Z6038,Z2152,Z2152⟩,⟨(R u123 Z3047 123),(R Z7369 u64 64),(R u123 Z3047 123),(R u123 Z3047 123)⟩,(R Z4331 u22 22)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5068 u78 78) u79 79) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u76 Z1442 76),(R (R Z5485 u22 22) u103 103),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2398 45),Z6378,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3430⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z5176 u78 78),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5584 u23 23),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u123 (R u113 Z2616 113) 123),(R Z6606 u40 40),(R u123 (R u113 Z2616 113) 123),(R u123 (R u113 Z2616 113) 123)⟩,Z3726⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5283 u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z1906 109),(R Z5846 u112 112),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2952,(R Z6880 u64 64),Z2952,Z2952⟩,(R Z4164 u78 78)⟩,⟨⟨(R Z1144 u88 88),(R Z5387 u20 20),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2191,Z6088,Z2191,Z2191⟩,⟨(R u123 Z3083 123),(R Z7542 u40 40),(R u123 Z3083 123),(R u123 Z3083 123)⟩,(R Z4362 u22 22)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5090 u22 22) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1468 29),(R Z5507 u22 22),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2509 113),Z6432,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3495⟩,⟨⟨(R Z481 u12 12),(R (R Z5199 u20 20) u79 79),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1760,(R Z5645 u112 112),Z1760,Z1760⟩,⟨(R Z2679 u120 120),(R Z6644 u108 108),(R Z2679 u120 120),(R Z2679 u120 120)⟩,Z3773⟩,⟨⟨Z931,(R (R Z5305 u79 79) u112 112),Z931,Z931⟩,⟨Z1965,Z5958,Z1965,Z1965⟩,⟨Z2984,(R Z7013 u40 40),Z2984,Z2984⟩,(R Z4220 u79 79)⟩,⟨⟨(R u93 Z1287 93),(R Z5415 u20 20),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2254,(R Z6142 u108 108),Z2254,Z2254⟩,⟨(R Z3179 u64 64),(R Z7696 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩,(R Z4452 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4628 u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1349,(R (R Z5438 u22 22) u112 112),Z1349,Z1349⟩,⟨(R u109 Z2325 109),(R Z6208 u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u96 Z3294 96),(R Z7748 u108 108),(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z5119 u78 78) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1499 93),(R Z5542 u23 23),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2530 49),(R Z6544 u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3596⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z5223 u23 23) u79 79),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1826,(R Z5699 u112 112),Z1826,Z1826⟩,⟨(R Z2782 u120 120),(R Z6724 u108 108),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3876⟩,⟨⟨Z1017,(R (R Z5333 u20 20) u23 23),Z1017,Z1017⟩,⟨(R (R (R Z2082 u72 72) u112 112) u120 120),Z6008,(R (R (R Z2082 u72 72) u112 112) u120 120),(R (R (R Z2082 u72 72) u112 112) u120 120)⟩,⟨(R u123 Z3032 123),(R Z7247 u64 64),(R u123 Z3032 123),(R u123 Z3032 123)⟩,(R Z4288 u20 20)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4706 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u123 Z1402 123),(R Z5471 u22 22),(R u123 Z1402 123),(R u123 Z1402 123)⟩,⟨(R u109 Z2363 109),Z6280,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3337,(R (R (R Z7802 u40 40) u64 64) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R Z5158 u78 78),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u96 (R u93 Z1583 93) 96),(R (R Z5565 u23 23) u103 103),(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u49 Z2579 49),Z6580,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3672⟩,⟨⟨(R Z693 u16 16),(R Z5246 u79 79),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1857,Z5814,Z1857,Z1857⟩,⟨(R Z2839 u103 103),(R Z6847 u64 64),(R Z2839 u103 103),(R Z2839 u103 103)⟩,(R (R Z4130 u22 22) u78 78)⟩,⟨⟨(R (R Z1065 u22 22) u23 23),(R Z5360 u20 20),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2170,Z6058,Z2170,Z2170⟩,⟨(R u123 Z3051 123),(R Z7396 u64 64),(R u123 Z3051 123),(R u123 Z3051 123)⟩,(R Z4336 u22 22)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z5073 u20 20) u22 22) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u96 Z1446 96),(R (R Z5489 u22 22) u112 112),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6388,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3455⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R Z5181 u78 78),(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5593 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2652 u20 20),(R Z6614 u40 40),(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3735⟩,⟨⟨(R (R Z905 u20 20) u22 22),(R (R (R Z5287 u79 79) u103 103) u112 112),(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨(R Z1945 u40 40),(R Z5854 u112 112),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2962,(R Z6900 u64 64),Z2962,Z2962⟩,(R (R Z4172 u78 78) u112 112)⟩,⟨⟨Z1186,(R (R (R Z5392 u20 20) u103 103) u112 112),Z1186,Z1186⟩,⟨(R Z2212 u59 59),Z6102,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3091,(R Z7560 u64 64),Z3091,Z3091⟩,(R Z4384 u23 23)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5096 u22 22) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1483 29),(R Z5512 u23 23),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2513 113),(R Z6448 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3503⟩,⟨⟨(R u76 Z499 76),(R (R Z5205 u20 20) u79 79),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1765,Z5652,Z1765,Z1765⟩,⟨(R u113 Z2713 113),Z6656,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3799⟩,⟨⟨Z936,(R Z5312 u79 79),Z936,Z936⟩,⟨Z1971,Z5968,Z1971,Z1971⟩,⟨Z2988,(R Z7035 u64 64),Z2988,Z2988⟩,(R Z4231 u79 79)⟩,⟨⟨Z1304,(R (R Z5419 u22 22) u23 23),Z1304,Z1304⟩,⟨(R u45 Z2298 45),Z6154,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3183,(R Z7707 u40 40),Z3183,Z3183⟩,Z4564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4643 u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1356,(R Z5444 u22 22),Z1356,Z1356⟩,⟨(R u45 Z2330 45),Z6224,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3318,(R Z7762 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z244,(R Z5124 u78 78),Z244,Z244⟩,⟨(R u96 (R u93 Z1527 93) 96),(R Z5550 u23 23),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u113 Z2550 113),Z6552,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3633⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z5229 u23 23) u79 79),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1833,Z5707,Z1833,Z1833⟩,⟨(R Z2786 u120 120),(R Z6747 u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3881⟩,⟨⟨Z1025,(R (R Z5338 u20 20) u23 23),Z1025,Z1025⟩,⟨(R u109 Z2116 109),Z6016,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u123 Z3037 123),(R Z7269 u40 40),(R u123 Z3037 123),(R u123 Z3037 123)⟩,(R Z4306 u20 20)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5058 u22 22) u78 78) u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1413,(R Z5475 u22 22),Z1413,Z1413⟩,⟨(R u45 Z2384 45),Z6362,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3355,(R (R Z7807 u40 40) u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u8 Z307 8),(R Z5164 u78 78),(R u8 Z307 8),(R u8 Z307 8)⟩,⟨(R u96 (R u80 Z1644 80) 96),(R Z5571 u23 23),(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨(R u113 Z2602 113),Z6588,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3682⟩,⟨⟨(R Z747 u16 16),(R Z5255 u79 79),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1866 u108 108),(R Z5822 u103 103),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u56 (R u24 Z2853 24) 56),(R Z6855 u64 64),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩,(R (R Z4135 u23 23) u78 78)⟩,⟨⟨(R u93 Z1082 93),(R Z5375 u20 20),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2182,Z6068,Z2182,Z2182⟩,⟨Z3068,(R Z7521 u64 64),Z3068,Z3068⟩,(R Z4342 u22 22)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z5080 u20 20) u78 78) u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u96 (R u76 Z1451 76) 96),(R (R Z5494 u22 22) u112 112),(R u96 (R u76 Z1451 76) 96),(R u96 (R u76 Z1451 76) 96)⟩,⟨(R u49 Z2490 49),Z6412,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3462⟩,⟨⟨(R u65 Z446 65),(R (R Z5186 u78 78) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1734,Z5624,Z1734,Z1734⟩,⟨Z2668,(R (R Z6627 u40 40) u64 64),Z2668,Z2668⟩,Z3758⟩,⟨⟨Z920,(R Z5295 u79 79),Z920,Z920⟩,⟨Z1953,Z5862,Z1953,Z1953⟩,⟨Z2972,(R Z6951 u40 40),Z2972,Z2972⟩,(R Z4184 u78 78)⟩,⟨⟨(R Z1197 u88 88),(R Z5400 u20 20),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2237 u108 108),Z6118,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3105,(R Z7596 u64 64),Z3105,Z3105⟩,(R (R Z4404 u23 23) u112 112)⟩⟩,⟨⟨⟨Z139,(R (R Z5101 u22 22) u78 78),Z139,Z139⟩,⟨(R u93 Z1487 93),(R (R Z5516 u23 23) u112 112),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2517 113),(R Z6504 u40 40),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3563⟩,⟨⟨Z512,(R (R Z5209 u22 22) u79 79),Z512,Z512⟩,⟨Z1789,Z5674,Z1789,Z1789⟩,⟨Z2734,(R Z6672 u64 64),Z2734,Z2734⟩,Z3830⟩,⟨⟨(R Z960 u20 20),(R (R Z5317 u20 20) u22 22),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1975,Z5980,Z1975,Z1975⟩,⟨Z2992,(R Z7087 u40 40),Z2992,Z2992⟩,(R Z4247 u79 79)⟩,⟨⟨Z1322,(R (R Z5424 u22 22) u23 23),Z1322,Z1322⟩,⟨(R u109 Z2313 109),Z6172,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3206,(R (R Z7717 u64 64) u108 108),Z3206,Z3206⟩,Z4580⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4602 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1330,(R (R Z5430 u22 22) u23 23),Z1330,Z1330⟩,⟨(R u109 Z2318 109),Z6194,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3233 u59 59) u64 64),Z7735,(R (R Z3233 u59 59) u64 64),(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨(R u76 Z181 76),(R (R Z5108 u23 23) u78 78),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u93 Z1492 93),(R Z5523 u23 23),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2523 49),Z6520,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3575⟩,⟨⟨(R Z536 u12 12),(R (R Z5215 u22 22) u79 79),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R Z1814 u103 103),(R (R Z5682 u103 103) u112 112),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2769,Z6690,Z2769,Z2769⟩,Z3861⟩,⟨⟨Z971,(R (R Z5324 u20 20) u22 22),Z971,Z971⟩,⟨(R Z1999 u40 40),Z5994,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2997,(R Z7136 u64 64),Z2997,Z2997⟩,(R (R Z4256 u20 20) u22 22)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4656 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1368,(R Z5451 u22 22),Z1368,Z1368⟩,⟨(R u45 Z2335 45),Z6252,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3325,(R Z7776 u108 108),Z3325,Z3325⟩⟩,⟨⟨Z283,(R Z5135 u78 78),Z283,Z283⟩,⟨(R u93 Z1535 93),(R Z5557 u23 23),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2555 113),(R Z6567 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3644⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z5237 u79 79),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1845,Z5801,Z1845,Z1845⟩,⟨Z2828,(R Z6817 u64 64),Z2828,Z2828⟩,Z3886⟩,⟨⟨(R Z1036 u88 88),(R Z5345 u20 20),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2146,Z6030,Z2146,Z2146⟩,⟨(R u123 Z3044 123),(R Z7352 u64 64),(R u123 Z3044 123),(R u123 Z3044 123)⟩,(R Z4317 u22 22)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5065 u78 78) u79 79) u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u32 32),(R (R Z5481 u22 22) u103 103),(R (R (R Z1439 u12 12) u20 20) u32 32),(R (R (R Z1439 u12 12) u20 20) u32 32)⟩,⟨(R u45 Z2395 45),(R Z6372 u40 40),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3417,(R (R Z7831 u64 64) u108 108),Z3417,Z3417⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z5171 u78 78) u103 103),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5578 u23 23) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2613 113),(R Z6600 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3716⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5279 u79 79),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u45 Z1873 45),Z5841,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u123 (R u113 Z2934 113) 123),(R Z6863 u108 108),(R u123 (R u113 Z2934 113) 123),(R u123 (R u113 Z2934 113) 123)⟩,(R (R Z4159 u78 78) u103 103)⟩,⟨⟨Z1140,(R Z5381 u20 20),Z1140,Z1140⟩,⟨Z2187,Z6080,Z2187,Z2187⟩,⟨(R u123 Z3079 123),(R (R Z7539 u40 40) u108 108),(R u123 Z3079 123),(R u123 Z3079 123)⟩,(R (R Z4352 u22 22) u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5087 u20 20) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u96 Z1457 96),(R (R Z5501 u22 22) u112 112),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u113 Z2506 113),(R Z6424 u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3488⟩,⟨⟨Z466,(R (R (R Z5194 u20 20) u23 23) u79 79),Z466,Z466⟩,⟨Z1755,(R Z5638 u112 112),Z1755,Z1755⟩,⟨(R Z2676 u120 120),(R Z6636 u108 108),(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3763⟩,⟨⟨Z925,(R Z5301 u79 79),Z925,Z925⟩,⟨Z1962,Z5890,Z1962,Z1962⟩,⟨Z2979,(R Z6993 u40 40),Z2979,Z2979⟩,(R (R Z4200 u23 23) u79 79)⟩,⟨⟨(R u29 Z1255 29),(R (R Z5409 u20 20) u112 112),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2248,Z6134,Z2248,Z2248⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7626 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,Z4432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4623 u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1343,(R (R Z5435 u22 22) u103 103),Z1343,Z1343⟩,⟨(R u109 Z2322 109),(R Z6202 u40 40),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3245,(R Z7744 u40 40),Z3245,Z3245⟩⟩,⟨⟨Z194,(R (R Z5113 u23 23) u78 78),Z194,Z194⟩,⟨(R u93 Z1496 93),(R Z5529 u23 23),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2527 49),(R Z6538 u40 40),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3586⟩,⟨⟨(R u76 Z547 76),(R (R Z5220 u22 22) u79 79),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1820,Z5691,Z1820,Z1820⟩,⟨Z2779,(R Z6706 u64 64),Z2779,Z2779⟩,Z3873⟩,⟨⟨Z985,(R (R Z5328 u20 20) u23 23),Z985,Z985⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z6002 u108 108),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u123 Z3029 123),(R (R Z7151 u40 40) u64 64),(R u123 Z3029 123),(R u123 Z3029 123)⟩,(R Z4276 u20 20)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4700 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u123 Z1395 123),(R (R Z5465 u22 22) u103 103),(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R u45 Z2339 45),(R Z6268 u108 108),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3331,(R (R Z7797 u40 40) u108 108),Z3331,Z3331⟩⟩,⟨⟨(R Z296 u72 72),(R Z5154 u78 78),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u29 Z1569 29),(R (R (R Z5561 u23 23) u103 103) u112 112),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2575,(R Z6574 u108 108),Z2575,Z2575⟩,Z3656⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5242 u79 79) u112 112),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1851,(R Z5808 u112 112),Z1851,Z1851⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6840 u40 40),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,(R (R Z4124 u78 78) u79 79)⟩,⟨⟨(R Z1040 u88 88),(R (R Z5355 u20 20) u103 103),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2156,Z6046,Z2156,Z2156⟩,⟨(R u123 Z3048 123),(R (R Z7370 u40 40) u108 108),(R u123 Z3048 123),(R u123 Z3048 123)⟩,(R Z4332 u22 22)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5070 u78 78) u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1443,(R (R Z5486 u22 22) u103 103),Z1443,Z1443⟩,⟨(R u109 Z2420 109),Z6380,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3451⟩,⟨⟨(R u8 Z354 8),(R Z5177 u78 78),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5585 u23 23),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2617 113),(R Z6608 u40 40),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3729⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5284 u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1924,Z5850,Z1924,Z1924⟩,⟨Z2953,(R Z6882 u64 64),Z2953,Z2953⟩,(R Z4167 u78 78)⟩,⟨⟨(R Z1145 u88 88),(R Z5388 u20 20),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2194,Z6090,Z2194,Z2194⟩,⟨(R u123 Z3085 123),(R Z7543 u40 40),(R u123 Z3085 123),(R u123 Z3085 123)⟩,(R Z4364 u22 22)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5093 u22 22) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1472 29),(R Z5508 u22 22),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2510 113),Z6436,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3496⟩,⟨⟨(R Z483 u12 12),(R (R Z5201 u20 20) u79 79),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1761,(R Z5646 u112 112),Z1761,Z1761⟩,⟨(R Z2680 u120 120),(R (R Z6651 u64 64) u108 108),(R Z2680 u120 120),(R Z2680 u120 120)⟩,Z3793⟩,⟨⟨Z932,(R (R Z5306 u79 79) u112 112),Z932,Z932⟩,⟨Z1966,Z5962,Z1966,Z1966⟩,⟨Z2985,(R (R Z7015 u40 40) u64 64),Z2985,Z2985⟩,(R (R Z4223 u79 79) u103 103)⟩,⟨⟨(R u93 Z1292 93),(R Z5416 u20 20),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2259,Z6146,Z2259,Z2259⟩,⟨(R Z3180 u64 64),(R Z7704 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩,Z4467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4632 u103 103) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1353,(R Z5440 u22 22),Z1353,Z1353⟩,⟨(R u109 Z2326 109),Z6212,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u96 Z3297 96),(R Z7750 u108 108),(R u96 Z3297 96),(R u96 Z3297 96)⟩⟩,⟨⟨(R u65 Z227 65),(R Z5120 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1506 29),(R (R Z5543 u23 23) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2531 49),Z6546,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3613⟩,⟨⟨(R u76 Z593 76),(R (R Z5226 u23 23) u79 79),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1827,(R Z5700 u112 112),Z1827,Z1827⟩,⟨(R Z2783 u120 120),(R Z6730 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3878⟩,⟨⟨Z1018,(R (R Z5334 u20 20) u23 23),Z1018,Z1018⟩,⟨(R u45 Z2084 45),Z6010,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u123 Z3033 123),(R Z7249 u40 40),(R u123 Z3033 123),(R u123 Z3033 123)⟩,(R Z4292 u20 20)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4708 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u123 Z1404 123),(R Z5472 u22 22),(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨(R (R Z2381 u78 78) u112 112),Z6284,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3341,(R Z7803 u40 40),Z3341,Z3341⟩⟩,⟨⟨Z300,(R Z5159 u78 78),Z300,Z300⟩,⟨(R u93 Z1590 93),(R (R Z5567 u23 23) u112 112),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2587 49),Z6582,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3675⟩,⟨⟨(R Z694 u16 16),(R Z5249 u79 79),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1860,Z5815,Z1860,Z1860⟩,⟨(R u56 Z2841 56),(R Z6848 u40 40),(R u56 Z2841 56),(R u56 Z2841 56)⟩,(R (R Z4131 u22 22) u78 78)⟩,⟨⟨(R u93 Z1070 93),(R Z5361 u20 20),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2171,Z6062,Z2171,Z2171⟩,⟨Z3052,(R Z7493 u40 40),Z3052,Z3052⟩,(R (R Z4338 u22 22) u103 103)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5075 u20 20) u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u76 Z1447 76),(R Z5491 u22 22),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6392,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3456⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),(R Z5182 u78 78),(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1712,Z5596,Z1712,Z1712⟩,⟨Z2662,(R Z6616 u40 40),Z2662,Z2662⟩,Z3737⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R (R Z5289 u79 79) u103 103),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨(R Z1946 u40 40),(R Z5855 u112 112),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2965,(R Z6909 u40 40),Z2965,Z2965⟩,(R Z4179 u78 78)⟩,⟨⟨Z1193,(R (R Z5395 u20 20) u103 103),Z1193,Z1193⟩,⟨(R u123 Z2229 123),Z6106,(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨Z3093,(R Z7587 u64 64),Z3093,Z3093⟩,(R (R Z4392 u23 23) u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5097 u22 22) u78 78) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1484 93),(R (R Z5513 u23 23) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2514 113),Z6496,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3505⟩,⟨⟨(R u76 Z500 76),(R (R Z5206 u20 20) u79 79),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1770,(R Z5667 u112 112),Z1770,Z1770⟩,⟨(R u113 Z2714 113),Z6658,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3800⟩,⟨⟨(R (R Z957 u20 20) u23 23),(R (R (R Z5313 u20 20) u22 22) u23 23),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1972,Z5974,Z1972,Z1972⟩,⟨Z2989,(R Z7045 u40 40),Z2989,Z2989⟩,(R (R Z4234 u79 79) u112 112)⟩,⟨⟨Z1307,(R (R Z5421 u22 22) u23 23),Z1307,Z1307⟩,⟨(R u45 Z2299 45),Z6156,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3195,(R Z7708 u40 40),Z3195,Z3195⟩,Z4566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4644 u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1357,(R Z5445 u22 22),Z1357,Z1357⟩,⟨(R u45 Z2331 45),(R Z6231 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3319,(R Z7767 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z247,(R Z5125 u78 78),Z247,Z247⟩,⟨(R u96 (R u93 Z1528 93) 96),(R (R Z5551 u23 23) u103 103),(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u113 Z2551 113),Z6554,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3637⟩,⟨⟨(R u76 Z599 76),(R (R (R Z5230 u23 23) u79 79) u112 112),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1834,(R Z5781 u112 112),Z1834,Z1834⟩,⟨Z2787,(R Z6763 u64 64),Z2787,Z2787⟩,Z3882⟩,⟨⟨Z1029,(R (R Z5339 u20 20) u23 23),Z1029,Z1029⟩,⟨(R u109 Z2121 109),Z6018,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u123 Z3038 123),(R (R Z7271 u40 40) u64 64),(R u123 Z3038 123),(R u123 Z3038 123)⟩,(R Z4308 u20 20)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5059 u23 23) u78 78) u79 79),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1417,(R (R Z5476 u22 22) u112 112),Z1417,Z1417⟩,⟨(R u45 Z2385 45),Z6364,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3357,(R Z7808 u40 40),Z3357,Z3357⟩⟩,⟨⟨(R u8 Z309 8),(R (R Z5166 u78 78) u103 103),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u96 (R u80 Z1648 80) 96),(R (R Z5572 u23 23) u112 112),(R u96 (R u80 Z1648 80) 96),(R u96 (R u80 Z1648 80) 96)⟩,⟨(R u123 (R u113 Z2603 113) 123),Z6590,(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩,Z3684⟩,⟨⟨(R Z748 u16 16),(R Z5256 u79 79),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1868 u108 108),(R (R Z5829 u103 103) u112 112),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R Z6856 u40 40) u108 108),(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩,(R (R Z4136 u23 23) u78 78)⟩,⟨⟨(R u93 Z1083 93),(R Z5376 u20 20),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z2183 u108 108),(R Z6070 u40 40),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3072,(R Z7523 u40 40),Z3072,Z3072⟩,(R Z4343 u22 22)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5082 u20 20) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u96 Z1452 96),(R Z5496 u22 22),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u49 Z2492 49),Z6414,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3463⟩,⟨⟨(R u65 Z452 65),(R Z5190 u78 78),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1735,(R (R Z5627 u103 103) u112 112),Z1735,Z1735⟩,⟨Z2669,(R (R Z6628 u40 40) u64 64),Z2669,Z2669⟩,Z3759⟩,⟨⟨Z921,(R Z5296 u79 79),Z921,Z921⟩,⟨Z1954,(R Z5866 u112 112),Z1954,Z1954⟩,⟨Z2973,(R Z6958 u64 64),Z2973,Z2973⟩,(R Z4187 u78 78)⟩,⟨⟨(R Z1198 u88 88),(R Z5401 u20 20),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2243,Z6120,Z2243,Z2243⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7604 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩,(R Z4412 u23 23)⟩⟩,⟨⟨⟨Z141,(R (R Z5102 u23 23) u78 78),Z141,Z141⟩,⟨(R u93 Z1488 93),(R Z5518 u23 23),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2518 113),(R Z6508 u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3564⟩,⟨⟨Z524,(R (R Z5210 u22 22) u79 79),Z524,Z524⟩,⟨Z1799,(R Z5675 u112 112),Z1799,Z1799⟩,⟨(R u56 Z2736 56),Z6674,(R u56 Z2736 56),(R u56 Z2736 56)⟩,Z3843⟩,⟨⟨Z967,(R (R Z5318 u20 20) u22 22),Z967,Z967⟩,⟨Z1976,Z5986,Z1976,Z1976⟩,⟨Z2993,(R Z7099 u40 40),Z2993,Z2993⟩,(R Z4248 u79 79)⟩,⟨⟨Z1323,(R (R Z5425 u22 22) u23 23),Z1323,Z1323⟩,⟨(R u109 Z2314 109),Z6178,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3207,(R Z7726 u64 64),Z3207,Z3207⟩,Z4584⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4604 u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1332,(R Z5431 u22 22),Z1332,Z1332⟩,⟨(R u109 Z2319 109),Z6196,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3234 u59 59) u64 64),(R Z7740 u64 64),(R (R Z3234 u59 59) u64 64),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨(R u76 Z182 76),(R (R Z5109 u23 23) u78 78),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u93 Z1493 93),(R Z5525 u23 23),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2524 49),Z6524,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3581⟩,⟨⟨(R u76 Z541 76),(R (R Z5216 u22 22) u79 79),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1815,(R Z5685 u103 103),Z1815,Z1815⟩,⟨Z2770,Z6692,Z2770,Z2770⟩,Z3863⟩,⟨⟨Z979,(R (R Z5325 u20 20) u22 22),Z979,Z979⟩,⟨(R Z2001 u40 40),Z5996,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2998,(R (R Z7145 u40 40) u108 108),Z2998,Z2998⟩,(R (R Z4258 u20 20) u23 23)⟩⟩,⟨⟨⟨Z35,(R Z4676 u112 112),Z35,Z35⟩,⟨(R Z1382 u59 59),(R Z5452 u22 22),(R Z1382 u59 59),(R Z1382 u59 59)⟩,⟨(R u45 Z2336 45),Z6256,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3326,(R (R Z7781 u64 64) u108 108),Z3326,Z3326⟩⟩,⟨⟨Z292,(R Z5136 u78 78),Z292,Z292⟩,⟨Z1553,(R Z5558 u23 23),Z1553,Z1553⟩,⟨(R u113 Z2556 113),(R Z6568 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3647⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z5238 u79 79),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1847,(R Z5802 u112 112),Z1847,Z1847⟩,⟨Z2831,(R Z6831 u40 40),Z2831,Z2831⟩,(R Z3942 u103 103)⟩,⟨⟨(R Z1037 u88 88),(R Z5346 u20 20),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2150,Z6034,Z2150,Z2150⟩,⟨(R u123 Z3045 123),(R Z7354 u40 40),(R u123 Z3045 123),(R u123 Z3045 123)⟩,(R Z4318 u22 22)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5066 u78 78) u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 Z1440 96),(R (R Z5482 u22 22) u103 103),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u45 Z2396 45),(R Z6374 u108 108),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3422,(R Z7847 u64 64),Z3422,Z3422⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R (R Z5173 u78 78) u112 112),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5579 u23 23) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2614 113),(R (R Z6602 u40 40) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3719⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5280 u79 79) u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1894,Z5842,Z1894,Z1894⟩,⟨(R u113 Z2939 113),(R (R Z6868 u64 64) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩,(R (R Z4160 u78 78) u103 103)⟩,⟨⟨(R Z1142 u88 88),(R Z5384 u20 20),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2188 u108 108),Z6082,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u123 Z3080 123),(R Z7540 u40 40),(R u123 Z3080 123),(R u123 Z3080 123)⟩,(R Z4358 u22 22)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5088 u22 22) u23 23) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u96 (R u76 Z1458 76) 96),(R (R Z5502 u22 22) u112 112),(R u96 (R u76 Z1458 76) 96),(R u96 (R u76 Z1458 76) 96)⟩,⟨(R u113 Z2507 113),Z6428,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3489⟩,⟨⟨Z476,(R (R Z5196 u20 20) u79 79),Z476,Z476⟩,⟨Z1756,Z5641,Z1756,Z1756⟩,⟨(R Z2677 u120 120),(R Z6638 u108 108),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3764⟩,⟨⟨Z926,(R Z5302 u79 79),Z926,Z926⟩,⟨Z1963,(R Z5926 u108 108),Z1963,Z1963⟩,⟨Z2982,(R Z7008 u64 64),Z2982,Z2982⟩,(R Z4216 u79 79)⟩,⟨⟨(R u93 Z1281 93),(R (R Z5410 u20 20) u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2250,Z6136,Z2250,Z2250⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7631 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,(R Z4440 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4624 u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1347,(R Z5436 u22 22),Z1347,Z1347⟩,⟨(R u109 Z2323 109),(R Z6204 u40 40),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3261,(R Z7745 u40 40),Z3261,Z3261⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z5114 u23 23) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1497 93),(R Z5530 u23 23),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2528 49),(R Z6540 u40 40),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3589⟩,⟨⟨(R u76 Z548 76),(R (R Z5221 u22 22) u79 79),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1821,(R Z5693 u112 112),Z1821,Z1821⟩,⟨Z2780,(R Z6708 u64 64),Z2780,Z2780⟩,Z3874⟩,⟨⟨Z986,(R (R Z5330 u20 20) u23 23),Z986,Z986⟩,⟨(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120),(R Z6004 u108 108),(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120),(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120)⟩,⟨(R u123 Z3030 123),(R (R Z7157 u64 64) u108 108),(R u123 Z3030 123),(R u123 Z3030 123)⟩,(R Z4280 u20 20)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4702 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u123 Z1396 123),(R Z5466 u22 22),(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨(R u109 Z2360 109),Z6272,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3333,(R (R Z7799 u40 40) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z5155 u78 78),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u96 (R u93 Z1580 93) 96),(R (R Z5563 u23 23) u103 103),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u49 Z2576 49),(R Z6576 u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3668⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5244 u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1854,(R Z5809 u112 112),Z1854,Z1854⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z6841 u108 108),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,(R (R Z4126 u20 20) u78 78)⟩,⟨⟨(R Z1041 u88 88),(R Z5357 u20 20),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2157,Z6050,Z2157,Z2157⟩,⟨(R u123 Z3049 123),(R (R Z7376 u40 40) u64 64),(R u123 Z3049 123),(R u123 Z3049 123)⟩,(R Z4333 u22 22)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5071 u78 78) u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u96 Z1444 96),(R (R Z5487 u22 22) u103 103),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6382,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3452⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R (R Z5178 u78 78) u112 112),(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5586 u23 23),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2628,(R Z6610 u40 40),Z2628,Z2628⟩,Z3732⟩,⟨⟨Z883,(R (R Z5285 u79 79) u103 103),Z883,Z883⟩,⟨Z1934,Z5851,Z1934,Z1934⟩,⟨Z2958,(R Z6893 u40 40),Z2958,Z2958⟩,(R Z4168 u78 78)⟩,⟨⟨Z1146,(R Z5389 u20 20),Z1146,Z1146⟩,⟨Z2198,Z6092,Z2198,Z2198⟩,⟨(R u123 Z3087 123),(R (R Z7545 u40 40) u64 64),(R u123 Z3087 123),(R u123 Z3087 123)⟩,(R Z4365 u22 22)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z5094 u22 22) u78 78) u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1473 29),(R Z5509 u23 23),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2511 113),Z6440,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3498⟩,⟨⟨(R u76 Z488 76),(R (R Z5202 u20 20) u79 79),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1762,Z5650,Z1762,Z1762⟩,⟨(R u49 Z2687 49),(R (R Z6652 u64 64) u108 108),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3794⟩,⟨⟨Z933,(R Z5310 u79 79),Z933,Z933⟩,⟨Z1967,Z5964,Z1967,Z1967⟩,⟨Z2986,(R Z7018 u108 108),Z2986,Z2986⟩,(R (R Z4224 u79 79) u103 103)⟩,⟨⟨(R u93 Z1293 93),(R Z5417 u20 20),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2266 u12 12),Z6148,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R Z3181 u64 64),(R (R Z7705 u40 40) u108 108),(R Z3181 u64 64),(R Z3181 u64 64)⟩,Z4476⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4639 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1354,(R Z5441 u22 22),Z1354,Z1354⟩,⟨(R u109 Z2328 109),Z6214,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u96 Z3303 96),(R (R Z7753 u64 64) u108 108),(R u96 Z3303 96),(R u96 Z3303 96)⟩⟩,⟨⟨(R u65 Z232 65),(R Z5121 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1507 29),(R Z5544 u23 23),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2532 49),Z6548,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3620⟩,⟨⟨(R u76 Z594 76),(R (R (R Z5227 u23 23) u79 79) u103 103),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1828,(R Z5701 u112 112),Z1828,Z1828⟩,⟨(R Z2784 u120 120),(R Z6740 u40 40),(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3879⟩,⟨⟨Z1019,(R (R (R Z5335 u20 20) u23 23) u112 112),Z1019,Z1019⟩,⟨(R u109 Z2110 109),Z6012,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u123 Z3034 123),(R Z7256 u64 64),(R u123 Z3034 123),(R u123 Z3034 123)⟩,(R (R Z4294 u20 20) u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4727,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u123 Z1406 123),(R (R Z5473 u22 22) u103 103),(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨Z2382,(R Z6292 u64 64),Z2382,Z2382⟩,⟨Z3351,(R Z7804 u40 40),Z3351,Z3351⟩⟩,⟨⟨(R u8 Z302 8),(R Z5162 u78 78),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u93 Z1594 93),(R Z5569 u23 23),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2588 49),Z6584,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3677⟩,⟨⟨(R Z695 u16 16),(R Z5252 u79 79),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1863,Z5816,Z1863,Z1863⟩,⟨(R u56 (R u24 Z2844 24) 56),(R Z6849 u108 108),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩,(R (R Z4132 u22 22) u78 78)⟩,⟨⟨(R u93 Z1076 93),(R Z5362 u20 20),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2179,Z6064,Z2179,Z2179⟩,⟨Z3066,(R Z7500 u64 64),Z3066,Z3066⟩,(R (R Z4340 u22 22) u103 103)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5078 u20 20) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1448,(R Z5492 u22 22),Z1448,Z1448⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z6400 u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3458⟩,⟨⟨(R u1 Z408 1),(R (R Z5184 u78 78) u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1723,Z5597,Z1723,Z1723⟩,⟨Z2663,(R Z6620 u40 40),Z2663,Z2663⟩,Z3738⟩,⟨⟨(R Z907 u20 20),(R (R Z5291 u79 79) u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1948 u40 40),(R Z5856 u112 112),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2969,(R Z6924 u40 40),Z2969,Z2969⟩,(R Z4180 u78 78)⟩,⟨⟨(R Z1195 u88 88),(R (R Z5396 u20 20) u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u123 Z2232 123),Z6108,(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨Z3096,(R Z7589 u40 40),Z3096,Z3096⟩,(R Z4396 u23 23)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5099 u22 22) u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1485 93),(R Z5514 u23 23),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2515 113),Z6500,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3506⟩,⟨⟨(R u76 Z501 76),(R (R Z5207 u20 20) u79 79),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1784,Z5669,Z1784,Z1784⟩,⟨(R u113 Z2719 113),Z6660,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3823⟩,⟨⟨(R (R Z958 u20 20) u23 23),(R (R Z5314 u20 20) u22 22),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1973,Z5976,Z1973,Z1973⟩,⟨Z2990,(R Z7060 u40 40),Z2990,Z2990⟩,(R (R Z4236 u79 79) u112 112)⟩,⟨⟨Z1317,(R (R Z5422 u22 22) u23 23),Z1317,Z1317⟩,⟨(R u45 Z2303 45),(R Z6166 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3201,(R Z7709 u40 40),Z3201,Z3201⟩,Z4568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4647 u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1358,(R Z5447 u22 22),Z1358,Z1358⟩,⟨(R u45 Z2332 45),(R Z6232 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3320,(R (R Z7769 u40 40) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u8 Z249 8),(R Z5126 u78 78),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R u96 (R u93 Z1530 93) 96),(R Z5552 u23 23),(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u113 Z2552 113),Z6556,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3639⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z5232 u23 23) u79 79),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1838,Z5786,Z1838,Z1838⟩,⟨(R u56 Z2792 56),(R Z6778 u64 64),(R u56 Z2792 56),(R u56 Z2792 56)⟩,Z3883⟩,⟨⟨Z1030,(R Z5340 u20 20),Z1030,Z1030⟩,⟨(R u109 Z2122 109),Z6020,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u123 Z3041 123),(R Z7291 u64 64),(R u123 Z3041 123),(R u123 Z3041 123)⟩,(R (R Z4313 u22 22) u23 23)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5060 u78 78) u79 79),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1434 u12 12) u20 20) u32 32),(R Z5478 u22 22),(R (R (R Z1434 u12 12) u20 20) u32 32),(R (R (R Z1434 u12 12) u20 20) u32 32)⟩,⟨(R u45 Z2386 45),Z6366,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3359,(R (R Z7811 u40 40) u64 64),Z3359,Z3359⟩⟩,⟨⟨Z318,(R (R (R Z5167 u78 78) u103 103) u112 112),Z318,Z318⟩,⟨(R u96 (R u80 Z1651 80) 96),(R Z5574 u23 23),(R u96 (R u80 Z1651 80) 96),(R u96 (R u80 Z1651 80) 96)⟩,⟨(R u113 Z2604 113),Z6592,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3688⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5274 u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1869 u108 108),(R (R Z5830 u103 103) u112 112),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u123 (R u113 Z2921 113) 123),(R Z6857 u40 40),(R u123 (R u113 Z2921 113) 123),(R u123 (R u113 Z2921 113) 123)⟩,(R Z4140 u78 78)⟩,⟨⟨Z1127,(R (R Z5377 u20 20) u112 112),Z1127,Z1127⟩,⟨(R Z2184 u108 108),(R Z6074 u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R Z3073 u59 59) u64 64),(R Z7530 u64 64),(R (R Z3073 u59 59) u64 64),(R (R Z3073 u59 59) u64 64)⟩,(R Z4344 u22 22)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z5083 u20 20) u78 78) u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u76 Z1453 76),(R Z5497 u22 22),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u49 Z2494 49),Z6416,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3464⟩,⟨⟨Z455,(R Z5191 u78 78),Z455,Z455⟩,⟨Z1736,(R Z5631 u103 103),Z1736,Z1736⟩,⟨Z2670,(R Z6630 u108 108),Z2670,Z2670⟩,Z3760⟩,⟨⟨Z922,(R Z5297 u79 79),Z922,Z922⟩,⟨Z1956,(R Z5867 u112 112),Z1956,Z1956⟩,⟨Z2975,(R Z6970 u64 64),Z2975,Z2975⟩,(R Z4188 u78 78)⟩,⟨⟨(R Z1199 u88 88),(R Z5402 u20 20),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2244,Z6126,Z2244,Z2244⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7605 u40 40) u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩,(R Z4414 u23 23)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z5103 u23 23) u78 78),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u93 Z1489 93),(R Z5519 u23 23),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2519 113),Z6512,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3566⟩,⟨⟨Z529,(R (R Z5212 u22 22) u79 79),Z529,Z529⟩,⟨Z1800,Z5678,Z1800,Z1800⟩,⟨Z2742,Z6676,Z2742,Z2742⟩,Z3847⟩,⟨⟨Z968,(R (R Z5320 u20 20) u22 22),Z968,Z968⟩,⟨Z1989,Z5988,Z1989,Z1989⟩,⟨Z2994,(R Z7120 u40 40),Z2994,Z2994⟩,(R Z4251 u79 79)⟩,⟨⟨Z1327,(R (R (R Z5426 u22 22) u23 23) u112 112),Z1327,Z1327⟩,⟨(R u109 Z2315 109),Z6180,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3208,(R Z7731 u64 64),Z3208,Z3208⟩,Z4587⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4612,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1341,(R Z5433 u22 22),Z1341,Z1341⟩,⟨(R u109 Z2320 109),Z6198,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3235 u64 64),(R (R Z7741 u40 40) u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u76 Z187 76),(R (R (R Z5110 u23 23) u78 78) u112 112),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u93 Z1494 93),(R Z5526 u23 23),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2525 49),Z6534,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3582⟩,⟨⟨(R u76 Z542 76),(R (R (R Z5217 u22 22) u79 79) u112 112),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R Z1817 u103 103),(R Z5688 u112 112),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2777,(R Z6698 u64 64),Z2777,Z2777⟩,Z3866⟩,⟨⟨Z980,(R (R Z5326 u20 20) u22 22),Z980,Z980⟩,⟨(R Z2002 u40 40),(R Z5998 u40 40),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u123 Z3026 123),(R Z7146 u40 40),(R u123 Z3026 123),(R u123 Z3026 123)⟩,(R (R Z4260 u20 20) u23 23)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4688,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1383 u59 59),(R Z5453 u22 22),(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨(R u45 Z2337 45),Z6260,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3327,(R Z7786 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z5137 u78 78),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u29 Z1565 29),(R (R Z5559 u23 23) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2557 113),(R Z6570 u40 40),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3649⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5240 u79 79),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1848,Z5805,Z1848,Z1848⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z6838 u64 64),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,Z3946⟩,⟨⟨(R Z1038 u88 88),(R (R Z5347 u20 20) u112 112),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2151,Z6036,Z2151,Z2151⟩,⟨(R u123 Z3046 123),(R Z7361 u64 64),(R u123 Z3046 123),(R u123 Z3046 123)⟩,(R Z4324 u22 22)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5067 u78 78) u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1441,(R (R (R Z5483 u22 22) u103 103) u112 112),Z1441,Z1441⟩,⟨(R u45 Z2397 45),(R Z6376 u108 108),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3427⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R Z5175 u78 78),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5580 u23 23) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u123 (R u113 Z2615 113) 123),(R (R Z6604 u40 40) u108 108),(R u123 (R u113 Z2615 113) 123),(R u123 (R u113 Z2615 113) 123)⟩,Z3725⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5282 u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z1905 109),(R Z5845 u112 112),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2946,(R Z6877 u64 64),Z2946,Z2946⟩,(R Z4163 u78 78)⟩,⟨⟨(R Z1143 u88 88),(R (R Z5385 u20 20) u112 112),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2189,Z6086,Z2189,Z2189⟩,⟨(R u123 Z3082 123),(R Z7541 u40 40),(R u123 Z3082 123),(R u123 Z3082 123)⟩,(R Z4360 u22 22)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5089 u22 22) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u76 Z1459 76),(R Z5506 u22 22),(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨(R u113 Z2508 113),Z6430,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3493⟩,⟨⟨Z478,(R (R Z5198 u20 20) u79 79),Z478,Z478⟩,⟨Z1759,Z5642,Z1759,Z1759⟩,⟨Z2678,(R Z6640 u108 108),Z2678,Z2678⟩,Z3765⟩,⟨⟨Z927,(R (R Z5304 u79 79) u112 112),Z927,Z927⟩,⟨Z1964,Z5954,Z1964,Z1964⟩,⟨Z2983,(R (R Z7009 u40 40) u108 108),Z2983,Z2983⟩,(R Z4219 u79 79)⟩,⟨⟨(R u93 Z1286 93),(R (R Z5411 u20 20) u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2253,(R Z6138 u40 40),Z2253,Z2253⟩,⟨Z3158,(R Z7689 u40 40),Z3158,Z3158⟩,Z4444⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4627 u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1348,(R Z5437 u22 22),Z1348,Z1348⟩,⟨(R u109 Z2324 109),(R Z6206 u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3291,(R (R Z7747 u40 40) u64 64),Z3291,Z3291⟩⟩,⟨⟨(R u1 Z201 1),(R Z5115 u78 78),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u93 Z1498 93),(R Z5531 u23 23),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2529 49),(R Z6542 u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3591⟩,⟨⟨(R Z564 u79 79),(R (R Z5222 u23 23) u79 79),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1822,Z5696,Z1822,Z1822⟩,⟨(R Z2781 u120 120),(R Z6723 u40 40),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3875⟩,⟨⟨Z988,(R (R (R Z5332 u20 20) u23 23) u103 103),Z988,Z988⟩,⟨(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120),Z6006,(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120),(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120)⟩,⟨(R u123 Z3031 123),(R Z7207 u40 40),(R u123 Z3031 123),(R u123 Z3031 123)⟩,(R Z4285 u20 20)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4704 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u123 Z1401 123),(R Z5470 u22 22),(R u123 Z1401 123),(R u123 Z1401 123)⟩,⟨(R u109 Z2361 109),Z6274,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3335,(R (R Z7800 u40 40) u108 108),Z3335,Z3335⟩⟩,⟨⟨(R Z298 u78 78),(R Z5156 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u96 (R u93 Z1581 93) 96),(R (R Z5564 u23 23) u103 103),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u49 Z2578 49),Z6578,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3670⟩,⟨⟨(R Z692 u16 16),(R Z5245 u79 79),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1856,(R Z5810 u112 112),Z1856,Z1856⟩,⟨(R (R Z2838 u103 103) u120 120),Z6842,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,(R (R Z4128 u20 20) u78 78)⟩,⟨⟨Z1042,(R (R Z5358 u20 20) u112 112),Z1042,Z1042⟩,⟨Z2159,Z6052,Z2159,Z2159⟩,⟨(R u123 Z3050 123),(R (R Z7382 u64 64) u108 108),(R u123 Z3050 123),(R u123 Z3050 123)⟩,(R Z4334 u22 22)⟩⟩,⟨⟨⟨Z88,(R (R Z5072 u78 78) u79 79),Z88,Z88⟩,⟨(R u96 (R u76 Z1445 76) 96),(R Z5488 u22 22),(R u96 (R u76 Z1445 76) 96),(R u96 (R u76 Z1445 76) 96)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6386,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3454⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R Z5180 u78 78),(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5592,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u56 Z2645 56),(R Z6612 u40 40),(R u56 Z2645 56),(R u56 Z2645 56)⟩,Z3733⟩,⟨⟨(R (R Z904 u20 20) u22 22),(R (R Z5286 u79 79) u103 103),(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,⟨Z1943,Z5852,Z1943,Z1943⟩,⟨Z2959,(R Z6894 u108 108),Z2959,Z2959⟩,(R (R Z4171 u78 78) u112 112)⟩,⟨⟨(R Z1147 u88 88),(R (R Z5391 u20 20) u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2210 u59 59),(R Z6098 u64 64),(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨Z3089,(R (R Z7551 u64 64) u108 108),Z3089,Z3089⟩,(R Z4368 u22 22)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5095 u22 22) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1476 29),(R Z5511 u23 23),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2512 113),(R Z6446 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3500⟩,⟨⟨(R u76 Z489 76),(R (R (R Z5203 u20 20) u79 79) u112 112),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1763,Z5651,Z1763,Z1763⟩,⟨(R u113 Z2708 113),Z6654,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3797⟩,⟨⟨Z934,(R Z5311 u79 79),Z934,Z934⟩,⟨Z1969,Z5966,Z1969,Z1969⟩,⟨Z2987,(R (R Z7021 u64 64) u108 108),Z2987,Z2987⟩,(R Z4227 u79 79)⟩,⟨⟨(R u93 Z1299 93),(R (R Z5418 u22 22) u23 23),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2297 45),Z6150,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3182 u64 64),(R Z7706 u40 40),(R Z3182 u64 64),(R Z3182 u64 64)⟩,Z4508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4640 u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1355,(R Z5442 u22 22),Z1355,Z1355⟩,⟨Z2329,Z6216,Z2329,Z2329⟩,⟨(R (R Z3311 u112 112) u120 120),(R Z7758 u64 64),(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z5122 u78 78) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1510 29),(R Z5545 u23 23),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2549 113),Z6550,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3632⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z5228 u23 23) u79 79),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1832,Z5705,Z1832,Z1832⟩,⟨Z2785,(R Z6741 u108 108),Z2785,Z2785⟩,Z3880⟩,⟨⟨Z1024,(R (R Z5337 u20 20) u23 23),Z1024,Z1024⟩,⟨(R u109 Z2115 109),Z6014,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u123 Z3035 123),(R Z7264 u64 64),(R u123 Z3035 123),(R u123 Z3035 123)⟩,(R (R Z4296 u20 20) u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5057 u20 20) u78 78) u79 79),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1407,(R Z5474 u22 22),Z1407,Z1407⟩,⟨(R u45 Z2383 45),Z6360,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3352,(R Z7805 u40 40),Z3352,Z3352⟩⟩,⟨⟨(R u8 Z305 8),(R Z5163 u78 78),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u96 (R u80 Z1642 80) 96),(R Z5570 u23 23),(R u96 (R u80 Z1642 80) 96),(R u96 (R u80 Z1642 80) 96)⟩,⟨(R u49 Z2591 49),Z6586,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3680⟩,⟨⟨(R Z746 u16 16),(R (R Z5253 u79 79) u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1865 u108 108),(R Z5820 u103 103),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 (R u24 Z2847 24) 56),Z6850,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩,(R (R Z4134 u23 23) u78 78)⟩,⟨⟨(R u93 Z1077 93),(R Z5373 u20 20),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2180,Z6066,Z2180,Z2180⟩,⟨Z3067,(R Z7514 u40 40),Z3067,Z3067⟩,(R Z4341 u22 22)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5079 u20 20) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u96 Z1450 96),(R Z5493 u22 22),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z6408,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,Z3460⟩,⟨⟨(R u65 Z440 65),(R (R Z5185 u78 78) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1733,Z5611,Z1733,Z1733⟩,⟨Z2664,(R (R Z6626 u40 40) u64 64),Z2664,Z2664⟩,Z3756⟩,⟨⟨(R Z908 u22 22),(R Z5292 u79 79),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1951,Z5861,Z1951,Z1951⟩,⟨Z2970,(R Z6931 u64 64),Z2970,Z2970⟩,(R Z4183 u78 78)⟩,⟨⟨(R Z1196 u88 88),(R Z5397 u20 20),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u123 Z2235 123),Z6114,(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨(R Z3104 u108 108),(R Z7590 u108 108),(R Z3104 u108 108),(R Z3104 u108 108)⟩,(R Z4397 u23 23)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5100 u22 22) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1486 93),(R Z5515 u23 23),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2516 113),(R Z6502 u40 40),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3524⟩,⟨⟨(R Z510 u78 78),(R (R (R Z5208 u22 22) u23 23) u79 79),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1788,Z5670,Z1788,Z1788⟩,⟨Z2731,Z6664,Z2731,Z2731⟩,Z3829⟩,⟨⟨(R (R Z959 u20 20) u23 23),(R (R Z5315 u20 20) u22 22),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1974,Z5978,Z1974,Z1974⟩,⟨Z2991,(R Z7067 u64 64),Z2991,Z2991⟩,(R Z4243 u79 79)⟩,⟨⟨Z1321,(R (R (R Z5423 u22 22) u23 23) u103 103),Z1321,Z1321⟩,⟨(R u45 Z2312 45),Z6170,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3205,(R (R Z7711 u40 40) u64 64),Z3205,Z3205⟩,(R Z4572 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4648 u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1359,(R Z5448 u22 22),Z1359,Z1359⟩,⟨(R u45 Z2333 45),Z6240,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3323,(R Z7770 u40 40),Z3323,Z3323⟩⟩,⟨⟨(R u8 Z258 8),(R Z5132 u78 78),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R u93 Z1531 93),(R (R Z5554 u23 23) u112 112),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2553 113),Z6560,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3641⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R Z5233 u23 23) u79 79),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R Z1839 u40 40),Z5788,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u56 Z2793 56),(R Z6798 u40 40),(R u56 Z2793 56),(R u56 Z2793 56)⟩,Z3884⟩,⟨⟨Z1031,(R Z5342 u20 20),Z1031,Z1031⟩,⟨Z2136,(R Z6026 u64 64),Z2136,Z2136⟩,⟨(R u123 Z3042 123),(R Z7312 u40 40),(R u123 Z3042 123),(R u123 Z3042 123)⟩,(R (R Z4314 u22 22) u23 23)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5061 u78 78) u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1437 u12 12) u20 20),(R Z5479 u22 22),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u45 Z2393 45),Z6368,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3395,(R (R Z7814 u40 40) u64 64),Z3395,Z3395⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z5169 u78 78) u103 103),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u96 (R Z1654 u88 88) 96),(R Z5575 u23 23),(R u96 (R Z1654 u88 88) 96),(R u96 (R Z1654 u88 88) 96)⟩,⟨(R u113 Z2605 113),(R Z6598 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3708⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5275 u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1870 u108 108),(R (R Z5831 u103 103) u112 112),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2928 113),(R Z6860 u40 40),(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4144 u78 78)⟩,⟨⟨Z1131,(R Z5379 u20 20),Z1131,Z1131⟩,⟨(R Z2185 u108 108),(R Z6076 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R Z3075 u59 59) u64 64),(R Z7531 u40 40),(R (R Z3075 u59 59) u64 64),(R (R Z3075 u59 59) u64 64)⟩,(R Z4345 u22 22)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5085 u20 20) u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u76 Z1455 76),(R Z5498 u22 22),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u49 Z2496 49),(R Z6418 u40 40),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3465⟩,⟨⟨Z459,(R Z5192 u78 78),Z459,Z459⟩,⟨Z1737,Z5635,Z1737,Z1737⟩,⟨Z2674,(R Z6632 u108 108),Z2674,Z2674⟩,Z3761⟩,⟨⟨Z923,(R (R Z5298 u79 79) u112 112),Z923,Z923⟩,⟨Z1957,(R Z5868 u112 112),Z1957,Z1957⟩,⟨Z2976,Z6988,Z2976,Z2976⟩,(R (R Z4192 u20 20) u79 79)⟩,⟨⟨Z1200,(R (R Z5403 u20 20) u112 112),Z1200,Z1200⟩,⟨Z2245,Z6130,Z2245,Z2245⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7611 u40 40) u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩,(R Z4416 u23 23)⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R Z5105 u23 23) u78 78),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u93 Z1490 93),(R Z5520 u23 23),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2521 113),Z6514,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3569⟩,⟨⟨Z530,(R (R Z5213 u22 22) u79 79),Z530,Z530⟩,⟨(R Z1812 u103 103),Z5679,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u56 Z2748 56),Z6678,(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3848⟩,⟨⟨Z969,(R (R Z5321 u20 20) u22 22),Z969,Z969⟩,⟨Z1996,Z5990,Z1996,Z1996⟩,⟨Z2995,Z7125,Z2995,Z2995⟩,(R Z4252 u79 79)⟩,⟨⟨Z1328,(R (R Z5428 u22 22) u23 23),Z1328,Z1328⟩,⟨(R u109 Z2316 109),Z6184,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3209,(R Z7733 u40 40),Z3209,Z3209⟩,(R Z4592 u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25766 ok25766)
