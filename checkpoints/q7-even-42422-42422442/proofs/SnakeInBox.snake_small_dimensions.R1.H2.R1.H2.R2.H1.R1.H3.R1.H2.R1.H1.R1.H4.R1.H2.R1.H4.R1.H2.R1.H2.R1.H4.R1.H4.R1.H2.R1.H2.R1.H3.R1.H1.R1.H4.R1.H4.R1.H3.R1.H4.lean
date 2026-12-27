import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s34871 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3457327) (lf 8560181070686570725444) (lf 548869)) (node (lf 3691405331) (lf 1080969471201927232) (lf 3691405331) (lf 3691405331)) (node (lf 7583965257) (lf 9150485876150976970798) (lf 7583965257) (lf 7583965257)) (node (lf 62129722466349) (lf 108856348868616) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 3154239499) (lf 3490139) (lf 3154239499) (lf 3154239499)) (node (lf 136901614297257) (lf 7379454321087469649950) (lf 136901614297257) (lf 136901614297257)) (node (lf 5973401673) (lf 9298077847537477845046) (lf 5973401673) (lf 5973401673)) (node (lf 16577880275) (lf 17179983884) (lf 16577880275) (lf 16577880275))) (node (node (lf 10551960982613777367054) (lf 900809546275553310) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1581121) (lf 9298122870339612098590) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 9298276029010826690656) (lf 1843297) (lf 1843297)) (node (lf 1693419988264583256) (lf 1153011674492731412) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12416524453) (lf 918829992434565166) (lf 12416524453) (lf 12416524453)) (node (lf 48933703852101) (lf 7379508371979579588652) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047274567) (lf 1062940781927301158) (lf 7047274567) (lf 7047274567)) (node (lf 17248952545) (lf 8707908128071660404772) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1597587) (lf 3440955) (lf 1153051260133146692) (lf 1597587)) (node (lf 11363716799950764670996) (lf 1117002666804314147) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 16443449555) (lf 9298276001523035996206) (lf 16443449555) (lf 16443449555)) (node (lf 139104127590573) (lf 82468740972552) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3556941843) (lf 3342697) (lf 3556941843) (lf 3556941843)) (node (lf 1007679) (lf 9150359766565317345310) (lf 1007679) (lf 1007679)) (node (lf 136904298930377) (lf 7896125303430559924288) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905641320629) (lf 140750776483852) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 29140078370853) (lf 1116979577060089886) (lf 29140078370853) (lf 29140078370853)) (node (lf 2105537) (lf 7379481348182792060968) (lf 2105537) (lf 2105537)) (node (lf 827459) (lf 130852286480392) (lf 827459) (lf 827459)) (node (lf 136905641238745) (lf 7305649325995941199894) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 8633859947400709554314) (lf 864790088998453300) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107668906183) (lf 8855301941074556616748) (lf 128107668906183) (lf 128107668906183)) (node (lf 15503777959) (lf 972885282054144068) (lf 15503777959) (lf 15503777959)) (node (lf 3318163) (lf 972868784883367974) (lf 3318163) (lf 3318163)))) (node (node (node (lf 107763146588293) (lf 3342661) (lf 1062968266563715152) (lf 107763146588293)) (node (lf 9002857885867424759956) (lf 1135019269370642508) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269451923604) (lf 8855337974269622157364) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16175194343) (lf 12348686344) (lf 16175194343) (lf 16175194343))) (node (node (lf 118208171532435) (lf 3277175) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362575925) (lf 8264952079822667284510) (lf 4362575925) (lf 4362575925)) (node (lf 1827027) (lf 8265060189303468556360) (lf 1827027) (lf 1827027)) (node (lf 66528440377431) (lf 1062939679260966926) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 1368103) (lf 1008913530189774888) (lf 1368103) (lf 1368103)) (node (lf 112713432342661) (lf 8265006128515753967656) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892515) (lf 747682760227078164) (lf 1892515) (lf 1892515)) (node (lf 68727329366109) (lf 8707836062781040951318) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1433647) (lf 1135014320561684532) (lf 1433647) (lf 1433647)) (node (lf 59928820162629) (lf 8855446056262632734764) (lf 59928820162629) (lf 59928820162629)) (node (lf 136904835899593) (lf 1062958374113345606) (lf 136904835899593) (lf 136904835899593)) (node (lf 3408153) (lf 108863999836230) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4899020807) (lf 3457359) (lf 1153056760375722092) (lf 4899020807)) (node (lf 135802102669479) (lf 1117015865977405536) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441649815) (lf 9298276004821570879540) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507192107241) (lf 140750776483848) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 153933104447496) (lf 3383707) (lf 153933104447496) (lf 153933104447496)) (node (lf 1564735) (lf 9150449838557864919070) (lf 1564735) (lf 1564735)) (node (lf 16980386013) (lf 9150548943038434689100) (lf 16980386013) (lf 16980386013)) (node (lf 136905775308983) (lf 118753162035214) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 8486322024707362447522) (lf 963864884029186092) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1035945575462789314) (lf 8855446054063609479208) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7852564517) (lf 101166076878884) (lf 7852564517) (lf 7852564517)) (node (lf 17249001695) (lf 7305793448880598712356) (lf 17249001695) (lf 17249001695))) (node (node (lf 12953444525) (lf 1135007169977540662) (lf 12953444525) (lf 12953444525)) (node (lf 7449747527) (lf 7527091332868290822190) (lf 7449747527) (lf 7449747527)) (node (lf 16040960235) (lf 1071975468972752984) (lf 16040960235) (lf 16040960235)) (node (lf 3522847) (lf 1098997068683182168) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1106053) (lf 3375413) (lf 972885277557784644) (lf 1106053)) (node (lf 12148170899) (lf 1116999922857476160) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192781) (lf 8855355985369596788782) (lf 62128917192781) (lf 62128917192781)) (node (lf 110016382146554406048989228) (lf 91262015356936) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3154370575) (lf 3408225) (lf 3154370575) (lf 3154370575)) (node (lf 864792845495992488) (lf 8855193846986918133790) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 8120967257) (lf 8855446061760190873654) (lf 8120967257) (lf 8120967257)) (node (lf 68727597867123) (lf 1044925280483049484) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1843393) (lf 918823944785068062) (lf 1843393) (lf 1843393)) (node (lf 175926223028284) (lf 9150666011339979096094) (lf 175926223028284) (lf 175926223028284)) (node (lf 1585320401457348688) (lf 85222083428360) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 136905775554793) (lf 1044936278552674324) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1044936279962468516) (lf 1008901984982138926) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 48933166948361) (lf 8855247897879028072492) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986798663) (lf 108864000450630) (lf 7986798663) (lf 7986798663)) (node (lf 141304224751841) (lf 1153051257985663012) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1409359877) (lf 3375425) (lf 140750776565830) (lf 1409359877)) (node (lf 134702322573477) (lf 1135017065582231619) (lf 134702322573477) (lf 134702322573477)) (node (lf 16443482329) (lf 8855256909476329340980) (lf 16443482329) (lf 16443482329)) (node (lf 9298240007368016167084) (lf 972867685371379720) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12147925139) (lf 3309933) (lf 12147925139) (lf 12147925139)) (node (lf 1564861) (lf 7379481342685233922078) (lf 1564861) (lf 1564861)) (node (lf 761931) (lf 9298077853035035983936) (lf 761931) (lf 761931)) (node (lf 139104933028069) (lf 1062968266563715084) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 88255274378863047984037892) (lf 774711505823563816) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 614467) (lf 9297942731852075089960) (lf 614467) (lf 614467)) (node (lf 876611) (lf 12349300748) (lf 876611) (lf 876611)) (node (lf 141303956054201) (lf 972878684648833046) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 59926403915789) (lf 918833285130903604) (lf 59926403915789) (lf 59926403915789)) (node (lf 127556839325892) (lf 7896107278036934131756) (lf 127556839325892) (lf 127556839325892)) (node (lf 66528037642341) (lf 1062957274601717828) (lf 66528037642341) (lf 66528037642341)) (node (lf 3514795) (lf 8560262118987189125158) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617319431) (lf 3293511) (lf 1071984262045827152) (lf 2617319431)) (node (lf 1499191) (lf 1080981569252753494) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 8855355988668131672116) (lf 48934106488855) (lf 48934106488855)) (node (lf 1080995317913796782) (lf 130854232637448) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 118209782210711) (lf 3424633) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094074925) (lf 7084369466302363254814) (lf 4094074925) (lf 4094074925)) (node (lf 1728667) (lf 8265105225299742343240) (lf 1728667) (lf 1728667)) (node (lf 65428660084791) (lf 1071947978161569806) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 30239321546759) (lf 1135014319756378152) (lf 30239321546759) (lf 30239321546759)) (node (lf 13758931077) (lf 7527172394363048755240) (lf 13758931077) (lf 13758931077)) (node (lf 1990851) (lf 1044920335634071572) (lf 1990851) (lf 1990851)) (node (lf 114852565098911132447113276) (lf 7305658340891777351716) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 11142112669538808283150) (lf 918834384642531382) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 100344827939109294114947140) (lf 9298239971626505338924) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789159081) (lf 1107994368239648838) (lf 132506789159081) (lf 132506789159081)) (node (lf 3522841) (lf 1071965575314260038) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1006739467) (lf 3277139) (lf 1006739467) (lf 1006739467)) (node (lf 105015642742935) (lf 1117024657037197379) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116066455) (lf 8265006136212335362102) (lf 135804116066455) (lf 135804116066455)) (node (lf 16175194345) (lf 130849266335752) (lf 16175194345) (lf 16175194345))) (node (node (lf 1302683) (lf 774706000279396382) (lf 1302683) (lf 1302683)) (node (lf 4228309039) (lf 8265042151815214858270) (lf 4228309039) (lf 4228309039)) (node (lf 1826911) (lf 9298167931624653324364) (lf 1826911) (lf 1826911)) (node (lf 16577781975) (lf 1044953867785797646) (lf 16577781975) (lf 16577781975))) (node (node (lf 1384489) (lf 1008913530458210348) (lf 1384489) (lf 1384489)) (node (lf 1035945575395639430) (lf 9298239969427482083368) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241477) (lf 972867689868099620) (lf 15638241477) (lf 15638241477)) (node (lf 140753999085790) (lf 7969885242734605287460) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 16174817455) (lf 918839882200645667) (lf 16174817455) (lf 16174817455)) (node (lf 6375923727) (lf 9297978763947629002798) (lf 6375923727) (lf 6375923727)) (node (lf 16040943787) (lf 140751984877656) (lf 16040943787) (lf 16040943787)) (node (lf 3309861) (lf 1071984267011932264) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597573) (lf 3506485) (lf 1098986069003206724) (lf 1597573)) (node (lf 8929043885775664726162) (lf 918844288233209928) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7718232147) (lf 8855401021365870575662) (lf 7718232147) (lf 7718232147)) (node (lf 139104127639757) (lf 118753161494536) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5570207763) (lf 3514795) (lf 5570207763) (lf 5570207763)) (node (lf 1116998273120780456) (lf 6641602572536254922782) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 14564384969) (lf 9298239977124063477814) (lf 14564384969) (lf 14564384969)) (node (lf 68727329300533) (lf 12348686348) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 319523) (lf 1008895937332641822) (lf 319523) (lf 319523)) (node (lf 1581247) (lf 7379472340983537303592) (lf 1581247) (lf 1581247)) (node (lf 17248821471) (lf 12349300744) (lf 17248821471) (lf 17248821471)) (node (lf 141303956299993) (lf 1062930883168305172) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 7181033515) (lf 1116988376039227438) (lf 7181033515) (lf 7181033515)) (node (lf 57729796874249) (lf 8264961094718503436332) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577798375) (lf 129754721378412) (lf 16577798375) (lf 16577798375)) (node (lf 141303956250849) (lf 891813892429758502) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 2483134469) (lf 3506497) (lf 1153040265150922822) (lf 2483134469)) (node (lf 101716973625493) (lf 1008918477656555596) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443449493) (lf 7896071253637961613364) (lf 16443449493) (lf 16443449493)) (node (lf 9298240007367613317292) (lf 101166210138120) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5838659603) (lf 3482023) (lf 5838659603) (lf 5838659603)) (node (lf 1564851) (lf 8855220868584682405918) (lf 1564851) (lf 1564851)) (node (lf 1007711) (lf 9298122889031309770816) (lf 1007711) (lf 1007711)) (node (lf 136905641205941) (lf 101165002031118) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 99517145063557) (lf 878307491728326696) (lf 99517145063557) (lf 99517145063557)) (node (lf 1663171) (lf 8264952085320225423400) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 108862053597198) (lf 1892581) (lf 1892581)) (node (lf 9445854497302812229816) (lf 1153029266813255702) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 11068532865973856059404) (lf 1008905279020367907) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1663051) (lf 7896125292435443646508) (lf 1663051) (lf 1663051)) (node (lf 66527500509225) (lf 140750642962500) (lf 66527500509225) (lf 66527500509225)) (node (lf 3211529) (lf 9076861025044543668262) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764852231) (lf 3457353) (lf 140753326932048) (lf 4764852231)) (node (lf 11437512784544503578646) (lf 1117010363385823299) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 103367511432038939215151174) (lf 8855401024664405458996) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 62129856913489) (lf 972885277557686280) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 963870386419851410) (lf 3219847) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8389107757) (lf 8855256897381701435422) (lf 8389107757) (lf 8389107757)) (node (lf 6510321741) (lf 8855446071655795523656) (lf 6510321741) (lf 6510321741)) (node (lf 13798700558169410289718) (lf 127555697704974) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 88858040197222780681601030) (lf 864785690750451747) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6912811079) (lf 9298059825442386935848) (lf 6912811079) (lf 6912811079)) (node (lf 7315726437) (lf 85222218137622) (lf 7315726437) (lf 7315726437)) (node (lf 141304224653501) (lf 1153012775078117412) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 11142328850567594819598) (lf 1008906383028650038) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130305886871749) (lf 7379508373079091216430) (lf 130305886871749) (lf 130305886871749)) (node (lf 8855486620552901755048) (lf 118755510911056) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3473693) (lf 129754720993360) (lf 3473693) (lf 3473693)))) (node (node (node (lf 3020005387) (lf 3473751) (lf 3020005387) (lf 3020005387)) (node (lf 9076653869361651925142) (lf 1135039060579942512) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076770979996205891734) (lf 7896107283534492270646) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17248952557) (lf 1062977062656868360) (lf 17248952557) (lf 17248952557))) (node (node (lf 156134677839884) (lf 783715955963707422) (lf 156134677839884) (lf 156134677839884)) (node (lf 12953575599) (lf 7896125284738862252062) (lf 12953575599) (lf 12953575599)) (node (lf 778327) (lf 8855446079352376918102) (lf 778327) (lf 778327)) (node (lf 9150697582724241866934) (lf 140753058463758) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 57727112224777) (lf 1135001675037114412) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259987013) (lf 7084333445201925619756) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676901) (lf 1098968479434702884) (lf 15906676901) (lf 15906676901)) (node (lf 135255903944894) (lf 1044925280483409956) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 1581229) (lf 963875884313002048) (lf 1581229) (lf 1581229)) (node (lf 12322920481182422974478) (lf 8265006131814288850990) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 62129722712141) (lf 1071986464089030764) (lf 62129722712141) (lf 62129722712141)) (node (lf 3309863) (lf 1071986466035187820) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597575) (lf 3506487) (lf 8707836088069808390212) (lf 1597575)) (node (lf 64324987297813) (lf 1008916274136809539) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728659) (lf 9150593962542034059310) (lf 1728659) (lf 1728659)) (node (lf 132507057823949) (lf 17179983880) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14161207443) (lf 3260771) (lf 14161207443) (lf 14161207443)) (node (lf 499755) (lf 7527046288075924013086) (lf 499755) (lf 499755)) (node (lf 136903762043081) (lf 8265042170506912530496) (lf 136903762043081) (lf 136903762043081)) (node (lf 13724936101522781798452) (lf 1044942872669356044) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1368227) (lf 1080953531370700830) (lf 1368227) (lf 1368227)) (node (lf 17248559293) (lf 8855211866882985787432) (lf 17248559293) (lf 17248559293)) (node (lf 17248821465) (lf 10402529288) (lf 17248821465) (lf 17248821465)) (node (lf 136905775325369) (lf 8781713109969049321492) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 15772000427) (lf 1135014320159031342) (lf 15772000427) (lf 15772000427)) (node (lf 99135754527523827993837576) (lf 7379562415175108132908) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16040911047) (lf 17181376667) (lf 16040911047) (lf 16040911047)) (node (lf 3195139) (lf 1062950678270148646) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630814725) (lf 3195205) (lf 1153049061244076102) (lf 4630814725)) (node (lf 134702859460757) (lf 1080976073842098252) (lf 134702859460757) (lf 134702859460757)) (node (lf 1098999269854691524) (lf 9298023803242437673012) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 7584210991) (lf 1062940778772611080) (lf 7584210991) (lf 7584210991))) (node (node (lf 5838659591) (lf 3277173) (lf 5838659591) (lf 5838659591)) (node (lf 1466523) (lf 7084360459103108497438) (lf 1466523) (lf 1466523)) (node (lf 1827037) (lf 9150666030031676768320) (lf 1827037) (lf 1827037)) (node (lf 16980549813) (lf 101166075904014) (lf 16980549813) (lf 16980549813))) (node (node (lf 8412526040113757855906) (lf 918841537642201128) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11953940559313576148996) (lf 9150404808059149271080) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1876131) (lf 130852286480398) (lf 1876131) (lf 1876131)) (node (lf 1024123) (lf 1062931982679932950) (lf 1024123) (lf 1024123))) (node (node (lf 12684992677) (lf 1080962877555081268) (lf 12684992677) (lf 12684992677)) (node (lf 15772246155) (lf 8265105209906579554348) (lf 15772246155) (lf 15772246155)) (node (lf 136905372803303) (lf 972886381565771846) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178765) (lf 107764488208452) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208417415) (lf 3490125) (lf 1153051262549065832) (lf 11208417415)) (node (lf 101717107957911) (lf 1080987066810892384) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215052822) (lf 9150593965840568942644) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13577312605488510992464) (lf 108857020432392) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1543675913) (lf 3441021) (lf 1543675913) (lf 1543675913)) (node (lf 12685058221) (lf 7527136360068471586846) (lf 12685058221) (lf 12685058221)) (node (lf 761933) (lf 9298239987019668127816) (lf 761933) (lf 761933)) (node (lf 16712130791) (lf 108857020432398) (lf 16712130791) (lf 16712130791))) (node (node (lf 127005875314855) (lf 900827139401121836) (lf 127005875314855) (lf 127005875314855)) (node (lf 127008023060679) (lf 9298077839840896450600) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852630117) (lf 1071941933532561430) (lf 7852630117) (lf 7852630117)) (node (lf 1153060609204125884) (lf 1044936279626416164) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 16040452263) (lf 1080963973643788342) (lf 16040452263) (lf 16040452263)) (node (lf 129756131049668) (lf 8855247898978539700270) (lf 129756131049668) (lf 129756131049668)) (node (lf 1925227) (lf 17180876880) (lf 1925227) (lf 1925227)) (node (lf 3408159) (lf 17181376592) (lf 3408159) (lf 3408159)))) (node (node (node (lf 5167751181) (lf 3359067) (lf 5167751181) (lf 5167751181)) (node (lf 106115288719541) (lf 6346436652957855711262) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332287348809) (lf 7896125297933001785398) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986913395) (lf 1108015258624950280) (lf 7986913395) (lf 7986913395))) (node (node (lf 1288063580368977934) (lf 819744752982736926) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1564855) (lf 9298077834343338311710) (lf 1564855) (lf 1564855)) (node (lf 1843423) (lf 9298239994716249522262) (lf 1843423) (lf 1843423)) (node (lf 66528440295513) (lf 7969669061156398088212) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 128104447402149) (lf 864786796906020910) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535120453641) (lf 8855220876281263800364) (lf 44535120453641) (lf 44535120453641)) (node (lf 9003074085041038983332) (lf 891803996086911014) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 17249050817) (lf 1107975676206120996) (lf 17249050817) (lf 17249050817))) (node (node (lf 1974465) (lf 1008911880586788928) (lf 1974465) (lf 1974465)) (node (lf 5436448841) (lf 7527172397661583638574) (lf 5436448841) (lf 5436448841)) (node (lf 68727060930661) (lf 1108016360619688046) (lf 68727060930661) (lf 68727060930661)) (node (lf 3375405) (lf 1108019661100728436) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 548871) (lf 3506479) (lf 8781541999571487998020) (lf 548871)) (node (lf 7717969971) (lf 1080971125838446656) (lf 7717969971) (lf 7717969971)) (node (lf 7584096337) (lf 9298059828740921819182) (lf 7584096337) (lf 7584096337)) (node (lf 68726792429645) (lf 5368807432) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 25840603750407) (lf 3539291) (lf 25840603750407) (lf 25840603750407)) (node (lf 106115288703145) (lf 7527028273677414498334) (lf 106115288703145) (lf 106115288703145)) (node (lf 8120901719) (lf 8265105215404137693238) (lf 8120901719) (lf 8120901719)) (node (lf 16577880243) (lf 747687700647411724) (lf 16577880243) (lf 16577880243))) (node (node (lf 999903581552459926) (lf 900806791725080606) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 175926223028284) (lf 8855446048566051340318) (lf 175926223028284) (lf 175926223028284)) (node (lf 12986944728738600517712) (lf 9298276037806919712880) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1693419988264484952) (lf 828753600833699860) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 15637749925) (lf 918841538044854318) (lf 15637749925) (lf 15637749925)) (node (lf 57729796874309) (lf 7527082324569524437036) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 1071947981182058534) (lf 7047274535) (lf 7047274535)) (node (lf 17248952513) (lf 1153049058962374692) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 7158066364012550996100) (lf 3473723) (lf 972886377069412422) (lf 7158066364012550996100)) (node (lf 101716973740197) (lf 1117002666804314179) (lf 101716973740197) (lf 101716973740197)) (node (lf 14564352149) (lf 7084369478396991160372) (lf 14564352149) (lf 14564352149)) (node (lf 130307497500845) (lf 101166075904008) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 172037) (lf 3359083) (lf 172037) (lf 172037)) (node (lf 417835) (lf 9297933719155262193694) (lf 417835) (lf 417835)) (node (lf 1117015867454570696) (lf 8265060184905422045248) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16980549875) (lf 118753162035212) (lf 16980549875) (lf 16980549875))) (node (node (lf 24741763391493) (lf 1134996726899245086) (lf 24741763391493) (lf 24741763391493)) (node (lf 1597507) (lf 8264925063722461151272) (lf 1597507) (lf 1597507)) (node (lf 827427) (lf 134150821412872) (lf 827427) (lf 827427)) (node (lf 136905641238713) (lf 738672807629848598) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1417261) (lf 878307492533633076) (lf 1417261) (lf 1417261)) (node (lf 128107668906181) (lf 9150449846254446313516) (lf 128107668906181) (lf 128107668906181)) (node (lf 9076870068535266164902) (lf 972885279906660420) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3350935) (lf 1044926379995037734) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3162439) (lf 1071975465952673872) (lf 1105927)) (node (lf 9002839869819446395028) (lf 1008923975214694486) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269854576788) (lf 9150485879449511854132) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16175194287) (lf 118759604551688) (lf 16175194287) (lf 16175194287))) (node (node (lf 118209782145171) (lf 3309943) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362575917) (lf 8855247890182446678046) (lf 4362575917) (lf 4362575917)) (node (lf 1827019) (lf 8855355999663247949896) (lf 1827019) (lf 1827019)) (node (lf 66528440377399) (lf 1071946878649925646) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 30239724216359) (lf 1080956280485314600) (lf 30239724216359) (lf 30239724216359)) (node (lf 15369576645) (lf 8855301938875533361192) (lf 15369576645) (lf 15369576645)) (node (lf 1990891) (lf 101165472841748) (lf 1990891) (lf 1990891)) (node (lf 14020088513050675347516) (lf 1153049058022850582) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 25841409253391) (lf 864791194952532022) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535388872717) (lf 9150593961442522431532) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835899561) (lf 1071965573368102982) (lf 136904835899561) (lf 136904835899561)) (node (lf 3424537) (lf 972886383511928902) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2751537157) (lf 3539279) (lf 2751537157) (lf 2751537157)) (node (lf 135802102669463) (lf 1135030262339436640) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415255) (lf 7379562420672666271798) (lf 135804250415255) (lf 135804250415255)) (node (lf 141303419363565) (lf 118753162035208) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 153937533648916) (lf 89620801413150) (lf 153937533648916) (lf 153937533648916)) (node (lf 4362592311) (lf 9298023791147809767454) (lf 4362592311) (lf 4362592311)) (node (lf 1810637) (lf 9298122895628379537484) (lf 1810637) (lf 1810637)) (node (lf 16577880279) (lf 127550328799246) (lf 16577880279) (lf 16577880279))) (node (node (lf 8486285992611741450374) (lf 1008900880973791267) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 963880284776317062) (lf 9150593959243499175976) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 6778560549) (lf 882795697320525860) (lf 6778560549) (lf 6778560549)) (node (lf 17249001663) (lf 882795692287361060) (lf 17249001663) (lf 17249001663))) (node (node (lf 1433773) (lf 900825483422728227) (lf 1433773) (lf 1433773)) (node (lf 5436399631) (lf 8264961095818015064110) (lf 5436399631) (lf 5436399631)) (node (lf 15906726091) (lf 1071975466825269336) (lf 15906726091) (lf 15906726091)) (node (lf 3178789) (lf 1108004267937939544) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138821) (lf 3391797) (lf 1044942872669454404) (lf 1138821)) (node (lf 16308936883) (lf 1135012670153392192) (lf 16308936883) (lf 16308936883)) (node (lf 62128917192777) (lf 9150503890549486485550) (lf 62128917192777) (lf 62128917192777)) (node (lf 110016824868412175078228012) (lf 12348145672) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1204243) (lf 3440993) (lf 1204243) (lf 1204243)) (node (lf 9150449853405433594024) (lf 9150341752166807830558) (lf 9150449853405433594024) (lf 9150449853405433594024)) (node (lf 8120901705) (lf 9150593966940080570422) (lf 8120901705) (lf 8120901705)) (node (lf 68727329415221) (lf 882796790993436684) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 15033958558) (lf 918821190502998046) (lf 15033958558) (lf 15033958558)) (node (lf 21475369022) (lf 9298239963929923944478) (lf 21475369022) (lf 21475369022)) (node (lf 1585320401457315920) (lf 85222217662472) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 136905775554777) (lf 1071957876316946452) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1400875) (lf 1008901980485607470) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 9297969755648862617644) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798631) (lf 12349300816) (lf 7986798631) (lf 7986798631)) (node (lf 141304224751809) (lf 1153052357497307172) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 2483101701) (lf 3408193) (lf 8560262136579375169606) (lf 2483101701)) (node (lf 103916265447589) (lf 1135017070347386952) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832836757) (lf 9297978767246163886132) (lf 14832836757) (lf 14832836757)) (node (lf 8855504637150434525356) (lf 1044925280483049480) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12147925125) (lf 3285391) (lf 12147925125) (lf 12147925125)) (node (lf 1548467) (lf 7527055295275178770462) (lf 1548467) (lf 1548467)) (node (lf 1007709) (lf 8265105220901695832128) (lf 1007709) (lf 1007709)) (node (lf 16980582645) (lf 1108015258624950284) (lf 16980582645) (lf 16980582645))) (node (node (lf 88255274414891845003001860) (lf 878296496611885096) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 680003) (lf 7084360464600666636328) (lf 680003) (lf 680003)) (node (lf 942147) (lf 129752774836236) (lf 942147) (lf 942147)) (node (lf 136904835801273) (lf 1071957876451164182) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 11068316684945203691532) (lf 918841538447507508) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1044953874296258756) (lf 8265042159511796252716) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 66528037642313) (lf 1071964473856475204) (lf 66528037642313) (lf 66528037642313)) (node (lf 3547567) (lf 1153040263003439142) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764803079) (lf 3342663) (lf 140753058463824) (lf 4764803079)) (node (lf 65424633258023) (lf 1080981565829988419) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426915254295) (lf 9150503893848021368884) (lf 65426915254295) (lf 65426915254295)) (node (lf 1974385) (lf 17181376520) (lf 1974385) (lf 1974385))) (node (node (lf 118209782145159) (lf 3449251) (lf 118209782145159) (lf 118209782145159)) (node (lf 499765) (lf 7379517371482252951582) (lf 499765) (lf 499765)) (node (lf 1663131) (lf 8855401035659521736776) (lf 1663131) (lf 1663131)) (node (lf 65427854778423) (lf 140748628738062) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 30239724199943) (lf 810742501865848876) (lf 30239724199943) (lf 30239724199943)) (node (lf 8412634141899923931268) (lf 8265042157312772997160) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990819) (lf 738675561106538518) (lf 1990819) (lf 1990819)) (node (lf 141304224719085) (lf 747687703466000420) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 11142328850567594852390) (lf 963870386754863158) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 100344237589254090412032012) (lf 9298276000423524368428) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136904835670185) (lf 140750777180230) (lf 136904835670185) (lf 136904835670185)) (node (lf 3375389) (lf 140750777417798) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2885787659) (lf 3359063) (lf 2885787659) (lf 2885787659)) (node (lf 135801968320663) (lf 1117024662070427760) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571270) (lf 8855301946572114755638) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17248952559) (lf 17180524552) (lf 17248952559) (lf 17248952559))) (node (node (lf 1269907) (lf 774708756708950046) (lf 1269907) (lf 1269907)) (node (lf 4228309023) (lf 8855337962174994251806) (lf 4228309023) (lf 4228309023)) (node (lf 6510338135) (lf 9150666036628746534988) (lf 6510338135) (lf 6510338135)) (node (lf 16577781943) (lf 1071975465952673806) (lf 16577781943) (lf 16577781943))) (node (node (lf 22542605918217) (lf 1080958479508570156) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646665) (lf 9298275998224501112872) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 1044925283906158628) (lf 15638241445) (lf 15638241445)) (node (lf 140753999085758) (lf 8560181053094384680996) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 1974447) (lf 918839888039215168) (lf 1974447) (lf 1974447)) (node (lf 7449665551) (lf 7379562416274619760686) (lf 7449665551) (lf 7449665551)) (node (lf 1071986469458493610) (lf 1062977065811017832) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3326245) (lf 1099005864776204392) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1138823) (lf 3359031) (lf 1107993268392165444) (lf 1138823)) (node (lf 1482805) (lf 963880277192015939) (lf 1482805) (lf 1482805)) (node (lf 12470512451469747699730) (lf 9150548926545760272430) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 139104127639725) (lf 127550328258568) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5570224147) (lf 3539297) (lf 5570224147) (lf 5570224147)) (node (lf 1116998273120764072) (lf 6715389548831227346974) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 16711885015) (lf 9298276005921082507318) (lf 16711885015) (lf 16711885015)) (node (lf 13724936103172250681444) (lf 129754720993292) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 352291) (lf 1008893184392585246) (lf 352291) (lf 352291)) (node (lf 12953559225) (lf 7527046293573482151976) (lf 12953559225) (lf 12953559225)) (node (lf 141302345474265) (lf 107762541953032) (lf 141302345474265) (lf 141302345474265)) (node (lf 141303956299961) (lf 140747421122580) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 90068884478223274941366282) (lf 1135002771930857507) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57730333745161) (lf 8855256905078282829868) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257863) (lf 130854233006190) (lf 15638257863) (lf 15638257863)) (node (lf 9482761497348356702400) (lf 101166210482214) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 4630618117) (lf 3522881) (lf 8707908146763358076998) (lf 4630618117)) (node (lf 134702591025317) (lf 1008918473160097859) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443482309) (lf 8265006135112823734324) (lf 16443482309) (lf 16443482309)) (node (lf 1957999) (lf 891803990382395400) (lf 1957999) (lf 1957999))) (node (node (lf 2080563207) (lf 3178869) (lf 2080563207) (lf 2080563207)) (node (lf 1564843) (lf 9150368773764572102686) (lf 1564843) (lf 1564843)) (node (lf 680011) (lf 8855446067257749012544) (lf 680011) (lf 680011)) (node (lf 16712114357) (lf 738672804676943886) (lf 16712114357) (lf 16712114357))) (node (node (lf 125906229469349) (lf 900812295390167080) (lf 125906229469349) (lf 125906229469349)) (node (lf 1728707) (lf 9150395800859894513704) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 10402529294) (lf 1925349) (lf 1925349)) (node (lf 9187586568371679461560) (lf 891795194960723990) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 11068532865973856010252) (lf 1008905283517022260) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 630859) (lf 8265060173910305767468) (lf 630859) (lf 630859)) (node (lf 108807456308923179341512744) (lf 140750642700356) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3260681) (lf 1153051258119880742) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2617434119) (lf 3539273) (lf 9076861052532334362712) (lf 2617434119)) (node (lf 11437512780695877238806) (lf 1135024764781297750) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 103366625961301253300994070) (lf 9150548929844295155764) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 62129722695761) (lf 1044942872669356040) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 963870385950048390) (lf 3375485) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1024061) (lf 9150404802561591132190) (lf 1024061) (lf 1024061)) (node (lf 8389402717) (lf 9150593976835685220424) (lf 8389402717) (lf 8389402717)) (node (lf 16712130803) (lf 130854232637454) (lf 16712130803) (lf 16712130803))) (node (node (lf 88859811084653856798556166) (lf 864785697394393132) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6912925767) (lf 7896125290236420390952) (lf 6912925767) (lf 6912925767)) (node (lf 7852597349) (lf 972862741730230294) (lf 7852597349) (lf 7852597349)) (node (lf 141304224522429) (lf 891813892295540772) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 11745452199) (lf 1008906378532118582) (lf 11745452199) (lf 11745452199)) (node (lf 130306960629957) (lf 7527082325669036064814) (lf 130306960629957) (lf 130306960629957)) (node (lf 9150634525732254580904) (lf 127553751547984) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3490077) (lf 130854232637520) (lf 3490077) (lf 3490077)))) (node (node (node (lf 5167489035) (lf 3490135) (lf 5167489035) (lf 5167489035)) (node (lf 9076626847213796245654) (lf 1135043456478969976) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061472918) (lf 8265042165009354391606) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17248952553) (lf 1099005860212703240) (lf 17248952553) (lf 17248952553))) (node (node (lf 156136825651220) (lf 783713201077731358) (lf 156136825651220) (lf 156136825651220)) (node (lf 1581247) (lf 8265060166213724373022) (lf 1581247) (lf 1581247)) (node (lf 6376054815) (lf 9150593984532266614870) (lf 6376054815) (lf 6376054815)) (node (lf 2039929) (lf 1108015258624950286) (lf 2039929) (lf 2039929))) (node (node (lf 1333122667058085896) (lf 1135014320024813612) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 40136939708425) (lf 7527055302971760164908) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547845) (lf 1107975678689460260) (lf 16443547845) (lf 16443547845)) (node (lf 17249050873) (lf 1062939679261327396) (lf 17249050873) (lf 17249050873))) (node (node (lf 1974445) (lf 963875879145463872) (lf 1974445) (lf 1974445)) (node (lf 12322920488879407054862) (lf 8855301942174068244526) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 62129722712109) (lf 1108015261108060268) (lf 62129722712109) (lf 62129722712109)) (node (lf 3326247) (lf 1108015263054217324) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204363) (lf 3522871) (lf 1153040265016705092) (lf 1204363)) (node (lf 11363464594523139899412) (lf 1008916280780783688) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 16309215443) (lf 9298167915131978907694) (lf 16309215443) (lf 16309215443)) (node (lf 139104396091597) (lf 81369229328392) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7748434236364146507923) (lf 3309923) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1007677) (lf 7895981169550786134046) (lf 1007677) (lf 1007677)) (node (lf 15101272265) (lf 8855337980866691924032) (lf 15101272265) (lf 15101272265)) (node (lf 13724936103172250566708) (lf 140750642249740) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1400995) (lf 1080950779504255006) (lf 1400995) (lf 1400995)) (node (lf 1581241) (lf 9150359772062875484200) (lf 1581241) (lf 1581241)) (node (lf 1153045214564942040) (lf 118757658394632) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 141303956283625) (lf 9076861015148939018260) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 11745452171) (lf 819754099167117364) (lf 11745452171) (lf 11745452171)) (node (lf 99135754527527676485861384) (lf 7527136367765052981292) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911015) (lf 891820488761327684) (lf 16040911015) (lf 16040911015)) (node (lf 3219847) (lf 140749837746214) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074183301) (lf 3227973) (lf 9076861042636729712710) (lf 11074183301)) (node (lf 134702322458773) (lf 1117004870861127756) (lf 134702322458773) (lf 134702322458773)) (node (lf 990910679371776148) (lf 7527172400960118521908) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 7449960495) (lf 140748628738056) (lf 7449960495) (lf 7449960495))) (node (node (lf 5838921751) (lf 3309941) (lf 5838921751) (lf 5838921751)) (node (lf 1400987) (lf 7379508364282998194206) (lf 1400987) (lf 1400987)) (node (lf 1810643) (lf 9298239982621621616704) (lf 1810643) (lf 1810643)) (node (lf 16443547829) (lf 90165322481678) (lf 16443547829) (lf 16443547829))) (node (node (lf 8412490009117514285188) (lf 963862690173468712) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953940561512599404548) (lf 7379562412976084877352) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1925351) (lf 17181138958) (lf 1925351) (lf 1925351)) (node (lf 1007731) (lf 1071939182068891670) (lf 1007731) (lf 1007731))) (node (node (lf 15906218149) (lf 1116991674574110772) (lf 15906218149) (lf 15906218149)) (node (lf 1053954476615417994) (lf 8855401020266358947884) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132506789404873) (lf 972886379418288198) (lf 132506789404873) (lf 132506789404873)) (node (lf 3244301) (lf 1044942878038360132) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355901063) (lf 3539277) (lf 1153052362060709992) (lf 13355901063)) (node (lf 105015777091751) (lf 1080987063388209219) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038389123694614) (lf 9298167918430513791028) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1657386792662171728) (lf 972886377069330440) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 5972877333) (lf 3473789) (lf 5972877333) (lf 5972877333)) (node (lf 16980091061) (lf 7896071241543333707806) (lf 16980091061) (lf 16980091061)) (node (lf 1024093) (lf 9298276015816687157320) (lf 1024093) (lf 1024093)) (node (lf 16712130775) (lf 972886377069330446) (lf 16712130775) (lf 16712130775))) (node (node (lf 100617059360903) (lf 918841537910636588) (lf 100617059360903) (lf 100617059360903)) (node (lf 118210990497927) (lf 8265105207707556298792) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315693637) (lf 1098963531296833558) (lf 7315693637) (lf 7315693637)) (node (lf 1153060608667254972) (lf 1062950678135930916) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 131403384971431) (lf 1080971125167358006) (lf 131403384971431) (lf 131403384971431)) (node (lf 129757137707210) (lf 9150395804158429397038) (lf 129757137707210) (lf 129757137707210)) (node (lf 7449976939) (lf 1044953871208480856) (lf 7449976939) (lf 7449976939)) (node (lf 3440927) (lf 1044953873154637912) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9887797121270128132100) (lf 3391835) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 101717107974313) (lf 6420223629252828135454) (lf 101717107974313) (lf 101717107974313)) (node (lf 66526963769431) (lf 8265060179407863906358) (lf 66526963769431) (lf 66526963769431)) (node (lf 7852679251) (lf 140753326931976) (lf 7852679251) (lf 7852679251))) (node (node (lf 1288081172555022350) (lf 864780749256523806) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 12819226783) (lf 8265105202209998159902) (lf 12819226783) (lf 12819226783)) (node (lf 1827031) (lf 9298276023513268551766) (lf 1827031) (lf 1827031)) (node (lf 66528306077785) (lf 828752501322055700) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12416524455) (lf 864786790463569966) (lf 12416524455) (lf 12416524455)) (node (lf 57730333745223) (lf 9150368781461153497132) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892455) (lf 91269867634726) (lf 1892455) (lf 1892455)) (node (lf 17249018097) (lf 140748494864420) (lf 17249018097) (lf 17249018097))) (node (node (lf 1080969475363537064) (lf 1008911876090257472) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 6510223437) (lf 7896107279136445759534) (lf 6510223437) (lf 6510223437)) (node (lf 62129722662957) (lf 140753461534830) (lf 62129722662957) (lf 62129722662957)) (node (lf 3391789) (lf 140753864425588) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 548875) (lf 3522863) (lf 9076689904751377694788) (lf 548875)) (node (lf 92487031301390908245950482) (lf 1116998271643877440) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53331750395977) (lf 7896125293534955274286) (lf 53331750395977) (lf 53331750395977)) (node (lf 68726792429613) (lf 127550328242184) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 2080497671) (lf 3318163) (lf 2080497671) (lf 2080497671)) (node (lf 136902151184565) (lf 7895963155152276619294) (lf 136902151184565) (lf 136902151184565)) (node (lf 66526963769417) (lf 8855401025763917086774) (lf 66526963769417) (lf 66526963769417)) (node (lf 1108019665060905138) (lf 882795691481792524) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 1581215) (lf 900827138461597726) (lf 1581215) (lf 1581215)) (node (lf 175926223028284) (lf 9150593953745941037086) (lf 175926223028284) (lf 175926223028284)) (node (lf 12986944728738600517712) (lf 10401972232) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1693419988130267224) (lf 1153012774004375572) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 128105521160357) (lf 963865988708352046) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535120437257) (lf 7896017206044386557996) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986864231) (lf 140748629696550) (lf 7986864231) (lf 7986864231)) (node (lf 17248821441) (lf 8781713118765142343716) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1089541) (lf 3522875) (lf 1044943972181082182) (lf 1089541)) (node (lf 101716973740181) (lf 1117002671837872200) (lf 101716973740181) (lf 101716973740181)) (node (lf 16443400389) (lf 7527091336166825705524) (lf 16443400389) (lf 16443400389)) (node (lf 139104127393965) (lf 891802890870751240) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 434197) (lf 3178861) (lf 434197) (lf 434197)) (node (lf 1007667) (lf 6641611579735509680158) (lf 1007667) (lf 1007667)) (node (lf 778333) (lf 8855355995265201438784) (lf 778333) (lf 778333)) (node (lf 139104664576181) (lf 130849266335756) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 29139809902597) (lf 1134993975838007326) (lf 29139809902597) (lf 29139809902597)) (node (lf 565315) (lf 8855220874082240544808) (lf 565315) (lf 565315)) (node (lf 843843) (lf 135250333057032) (lf 843843) (lf 843843)) (node (lf 141303956185305) (lf 828753600967917590) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 24741897609229) (lf 900818892459933748) (lf 24741897609229) (lf 24741897609229)) (node (lf 1044953874296258756) (lf 9298023798844391161900) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1908841) (lf 1044942876092203076) (lf 1908841) (lf 1908841)) (node (lf 3449251) (lf 1062940778772955174) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1006706695) (lf 3211591) (lf 140751984590928) (lf 1006706695)) (node (lf 9002857884217955877012) (lf 1008923970718318659) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 7896125296833490157620) (lf 1761367) (lf 1761367)) (node (lf 16040943791) (lf 127555697704968) (lf 16040943791) (lf 16040943791))) (node (node (lf 100615985488007) (lf 3342711) (lf 100615985488007) (lf 100615985488007)) (node (lf 532541) (lf 9150395795362336374814) (lf 532541) (lf 532541)) (node (lf 1826971) (lf 9150503904843137646664) (lf 1826971) (lf 1826971)) (node (lf 66528440279127) (lf 140748494503950) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 25841275035655) (lf 1116985077504344104) (lf 25841275035655) (lf 25841275035655)) (node (lf 13490495621) (lf 9150449844055423057960) (lf 13490495621) (lf 13490495621)) (node (lf 1925315) (lf 101165002874900) (lf 1925315) (lf 1925315)) (node (lf 14020088513050675216444) (lf 9076861016248450646038) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 34637770711055) (lf 864791188510081078) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928820162573) (lf 9298167914032467279916) (lf 59928820162573) (lf 59928820162573)) (node (lf 136905372803273) (lf 1071965571220619334) (lf 136905372803273) (lf 136905372803273)) (node (lf 3473689) (lf 1044943977549987910) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4899282953) (lf 3244369) (lf 4899282953) (lf 4899282953)) (node (lf 100617327796375) (lf 1135030259721961539) (lf 100617327796375) (lf 100617327796375)) (node (lf 118211661586583) (lf 7527136373262611120182) (lf 118211661586583) (lf 118211661586583)) (node (lf 16175194349) (lf 127550328799240) (lf 16175194349) (lf 16175194349))) (node (node (lf 153937533648904) (lf 112163272884259) (lf 153937533648904) (lf 153937533648904)) (node (lf 4362592303) (lf 7527172388865490616350) (lf 4362592303) (lf 4362592303)) (node (lf 2072797) (lf 8855446073854818779212) (lf 2072797) (lf 2072797)) (node (lf 16577880247) (lf 129749620490254) (lf 16577880247) (lf 16577880247))) (node (node (lf 8486322021408760414342) (lf 1008900885470511148) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1035937878814244998) (lf 9298167911833444024360) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906709733) (lf 891802896575283236) (lf 15906709733) (lf 15906709733)) (node (lf 17248936159) (lf 8560172045895129923620) (lf 17248936159) (lf 17248936159))) (node (node (lf 1433769) (lf 900825483422752832) (lf 1433769) (lf 1433769)) (node (lf 7449747471) (lf 8855256906177794457646) (lf 7449747471) (lf 7449747471)) (node (lf 15906726059) (lf 1098997064589541464) (lf 15906726059) (lf 15906726059)) (node (lf 3195173) (lf 140751985377368) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 1062957271447371844) (lf 1204357)) (node (lf 12282388627) (lf 1135012667535679552) (lf 12282388627) (lf 12282388627)) (node (lf 12396716473473078755400) (lf 9298077843139431333934) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 139104396091627) (lf 108856348885000) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1543675923) (lf 3473761) (lf 1543675923) (lf 1543675923)) (node (lf 1116998273120780468) (lf 9297915704756752678942) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 12691900407449987498056) (lf 9298167919530025418806) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 68727597867109) (lf 891803990382395404) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1335331) (lf 918841536971112478) (lf 1335331) (lf 1335331)) (node (lf 21475369020) (lf 9298275992726942973982) (lf 21475369020) (lf 21475369020)) (node (lf 1585320401323098192) (lf 90170355646472) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 136905775554745) (lf 140749837598740) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3154485291) (lf 1008913530592428078) (lf 3154485291) (lf 3154485291)) (node (lf 57730333810761) (lf 7084369473998944649260) (lf 57730333810761) (lf 57730333810761)) (node (lf 6912794663) (lf 118759605100632) (lf 6912794663) (lf 6912794663)) (node (lf 141304224686305) (lf 1153055656032239652) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 4630585349) (lf 3440961) (lf 8707836089169320017990) (lf 4630585349)) (node (lf 103916265447573) (lf 963882476215304259) (lf 103916265447573) (lf 103916265447573)) (node (lf 16443449541) (lf 7379562419573154644020) (lf 16443449541) (lf 16443449541)) (node (lf 9298240007368015970476) (lf 1062939679260966920) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 98966046916740) (lf 3408241) (lf 98966046916740) (lf 98966046916740)) (node (lf 1548459) (lf 7895990176750040891422) (lf 1548459) (lf 1548459)) (node (lf 778323) (lf 8855401031261475225664) (lf 778323) (lf 778323)) (node (lf 139104933028021) (lf 140753326931980) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 88255274414894044026257412) (lf 783718705078321192) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1614019) (lf 7527082322370501181480) (lf 1614019) (lf 1614019)) (node (lf 548899) (lf 90170355646478) (lf 548899) (lf 548899)) (node (lf 9445854497302812360920) (lf 140749837615126) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 11068532865973856059428) (lf 963869287243235380) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 127557845983430) (lf 8855337969871575646252) (lf 127557845983430) (lf 127557845983430)) (node (lf 66528037642281) (lf 1098986069473263684) (lf 66528037642281) (lf 66528037642281)) (node (lf 3383707) (lf 8707908129171172032550) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1543626759) (lf 3408201) (lf 1071986461069115472) (lf 1543626759)) (node (lf 65424633159703) (lf 1080981571400237142) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426781003847) (lf 9298077846437966217268) (lf 65426781003847) (lf 65426781003847)) (node (lf 62129856946281) (lf 891820483057057800) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 819742003734659206) (lf 3539321) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8389107765) (lf 7527091324072197799966) (lf 8389107765) (lf 8389107765)) (node (lf 999920077649821850) (lf 9150548940839411433544) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 13798705064518622167094) (lf 12348686350) (lf 13798705064518622167094) (lf 13798705064518622167094))) (node (node (lf 56628540203047) (lf 819749701120606252) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630279) (lf 8855337967672552390696) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 101165472858134) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141304224719069) (lf 7969741127546529169444) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 11142328842320922066958) (lf 963877534855512118) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 100344827939109294114947084) (lf 6715425586424339398702) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9150666052579048063176) (lf 140750776918086) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3391773) (lf 118759604551760) (lf 3391773) (lf 3391773)))) (node (node (node (lf 5033271307) (lf 3408215) (lf 5033271307) (lf 5033271307)) (node (lf 7010591510958326464662) (lf 1135039058432458864) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191327264458147414166) (lf 9150449851752004452406) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303419347177) (lf 1044953867785797640) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1269899) (lf 774706001822973982) (lf 1269899) (lf 1269899)) (node (lf 4228243487) (lf 9150485867354883948574) (lf 4228243487) (lf 4228243487)) (node (lf 794719) (lf 9298239989218691383372) (lf 794719) (lf 794719)) (node (lf 16577650871) (lf 140751984590862) (lf 16577650871) (lf 16577650871))) (node (node (lf 57727112241189) (lf 1080971124496269356) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120453701) (lf 6641611587432091074604) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443613413) (lf 1062939682415673380) (lf 16443613413) (lf 16443613413)) (node (lf 140753998954686) (lf 1153030367264423972) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 1417385) (lf 918839882200670272) (lf 1417385) (lf 1417385)) (node (lf 12322920488879407054918) (lf 7527136368864564609070) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 1941613) (lf 1071984265065775208) (lf 1941613) (lf 1941613)) (node (lf 3162407) (lf 1108013064030961768) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204359) (lf 3408183) (lf 140750642348100) (lf 1204359)) (node (lf 64324987412517) (lf 963880284506996808) (lf 64324987412517) (lf 64324987412517)) (node (lf 1761491) (lf 9298122879135705120814) (lf 1761491) (lf 1761491)) (node (lf 130307900154029) (lf 129749619949576) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10134659219) (lf 3162467) (lf 10134659219) (lf 10134659219)) (node (lf 516157) (lf 7084324430306089467934) (lf 516157) (lf 516157)) (node (lf 123709622509769) (lf 7527172407557188288576) (lf 123709622509769) (lf 123709622509769)) (node (lf 13724936103172250681396) (lf 17181376524) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 417827) (lf 1008913529518686238) (lf 417827) (lf 417827)) (node (lf 141300197728441) (lf 7895981175048344272936) (lf 141300197728441) (lf 141300197728441)) (node (lf 15101305049) (lf 108862053597192) (lf 15101305049) (lf 15101305049)) (node (lf 136905775456473) (lf 1153040261795479572) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 11745468587) (lf 1135002774548742190) (lf 11745468587) (lf 11745468587)) (node (lf 99135754527527676485877828) (lf 9150404810258172526636) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257831) (lf 134152767889524) (lf 15638257831) (lf 15638257831)) (node (lf 3162371) (lf 972878685722574886) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483200005) (lf 3547567) (lf 8781695123058330501190) (lf 2483200005)) (node (lf 134702591025301) (lf 1008918479804039244) (lf 134702591025301) (lf 134702591025301)) (node (lf 14832672917) (lf 8855301945472603127860) (lf 14832672917) (lf 14832672917)) (node (lf 62129856929839) (lf 91264834125832) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 3691241495) (lf 3195253) (lf 3691241495) (lf 3691241495)) (node (lf 1564827) (lf 9297942726354516951070) (lf 1564827) (lf 1564827)) (node (lf 1007699) (lf 9150593972437638709312) (lf 1007699) (lf 1007699)) (node (lf 16980549861) (lf 891795194289242126) (lf 16980549861) (lf 16980549861))) (node (node (lf 99517413499013) (lf 900827139132686376) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613893) (lf 7084369471799921393704) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 127553751547918) (lf 1990885) (lf 1990885)) (node (lf 9445854497302006923448) (lf 972859988790345750) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 11611234469) (lf 1008905279020490804) (lf 11611234469) (lf 11611234469)) (node (lf 15772262603) (lf 9150503889449974857772) (lf 15772262603) (lf 15772262603)) (node (lf 108807751456828358694338600) (lf 108862053679174) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3293449) (lf 1153052357631524902) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764917767) (lf 3391821) (lf 1153051261475323992) (lf 4764917767)) (node (lf 11437512784544503480342) (lf 1135024762163740739) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 103367511432038939215151126) (lf 9298122882434240004148) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13577312605488510992464) (lf 1071964470836232200) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 963870386419851398) (lf 3391869) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12953559221) (lf 9297978755151535980574) (lf 12953559221) (lf 12953559221)) (node (lf 794717) (lf 9298167929425630068808) (lf 794717) (lf 794717)) (node (lf 136905775538391) (lf 17181376526) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 88859811120682653817520134) (lf 878307491996762156) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5839052807) (lf 8265060171711282511912) (lf 5839052807) (lf 5839052807)) (node (lf 7047258181) (lf 1044920335768289302) (lf 7047258181) (lf 7047258181)) (node (lf 1153060609204256988) (lf 101166076264484) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 16040452267) (lf 1008913531129298998) (lf 16040452267) (lf 16040452267)) (node (lf 1062970472097464516) (lf 7896017207143898185774) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9150666052579047833768) (lf 129752774836304) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3522845) (lf 134152767570000) (lf 3522845) (lf 3522845)))) (node (node (node (lf 3020005381) (lf 3539287) (lf 3020005381) (lf 3020005381)) (node (lf 9076653869361651826838) (lf 1135043453861691459) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 8855337975369133785142) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153054011731837160) (lf 140753058463752) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 156136825651212) (lf 810737553727979550) (lf 156136825651212) (lf 156136825651212)) (node (lf 12819292335) (lf 8855355976573503766558) (lf 12819292335) (lf 12819292335)) (node (lf 778271) (lf 9298167937122211463254) (lf 778271) (lf 778271)) (node (lf 66528440393833) (lf 828744804740546580) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1333122667058069512) (lf 810743593928343587) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 48933703852103) (lf 7895990184446622285868) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443547813) (lf 140748495478820) (lf 16443547813) (lf 16443547813)) (node (lf 17249050865) (lf 1071946878650286116) (lf 17249050865) (lf 17249050865))) (node (node (lf 1581225) (lf 963877535526600768) (lf 1581225) (lf 1581225)) (node (lf 12322920488879407022094) (lf 9150449847353957941294) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 68726792478797) (lf 140753327317100) (lf 68726792478797) (lf 68726792478797)) (node (lf 3457321) (lf 140753327554668) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1597579) (lf 3359035) (lf 1153049061109858372) (lf 1597579)) (node (lf 11363716799950764785700) (lf 1080973872671359048) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 14430134419) (lf 9150666020136072118318) (lf 14430134419) (lf 14430134419)) (node (lf 139104396091565) (lf 140747420631048) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1220629) (lf 3211625) (lf 1220629) (lf 1220629)) (node (lf 516147) (lf 8264916051025648255006) (lf 516147) (lf 516147)) (node (lf 16711950553) (lf 9150485886046581620800) (lf 16711950553) (lf 16711950553)) (node (lf 139104933028083) (lf 108857020432396) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1466531) (lf 1080971123556745246) (lf 1466531) (lf 1466531)) (node (lf 17248559289) (lf 9297933724652820332584) (lf 17248559289) (lf 17248559289)) (node (lf 843877) (lf 127553751547912) (lf 843877) (lf 843877)) (node (lf 141303956283609) (lf 1153051256911921172) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 15772016811) (lf 864790088797028387) (lf 15772016811) (lf 15772016811)) (node (lf 119310502125765) (lf 7896071249239915102252) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577781959) (lf 891820486613844036) (lf 16577781959) (lf 16577781959)) (node (lf 3260675) (lf 882796791798988838) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221666949) (lf 3260741) (lf 1153051260267364422) (lf 13221666949)) (node (lf 6936804533563976614036) (lf 1135019267223158860) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098999269854691476) (lf 7896107282434980642868) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 7449927727) (lf 107764488110088) (lf 7449927727) (lf 7449927727))) (node (node (lf 47832447049751) (lf 3162487) (lf 47832447049751) (lf 47832447049751)) (node (lf 855787295240175770) (lf 7527082316872943042590) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1810635) (lf 9298276011418640646208) (lf 1810635) (lf 1810635)) (node (lf 9298276040563618513076) (lf 972867685371379726) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 8412526037914533249156) (lf 1008898686447255592) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13758963909) (lf 7527136365566029725736) (lf 13758963909) (lf 13758963909)) (node (lf 1990887) (lf 698140415546802196) (lf 1990887) (lf 1990887)) (node (lf 1007723) (lf 140747555340310) (lf 1007723) (lf 1007723))) (node (node (lf 15906349229) (lf 1135006073083625524) (lf 15906349229) (lf 15906349229)) (node (lf 1679437) (lf 9150548925446248644652) (lf 1679437) (lf 1679437)) (node (lf 128108608430249) (lf 1044943975603830854) (lf 128108608430249) (lf 128108608430249)) (node (lf 3293453) (lf 1062957276547874884) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13356032135) (lf 3359055) (lf 9076870070726705397868) (lf 13356032135)) (node (lf 105015777091735) (lf 1080987068958376032) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804250415315) (lf 9150666023434607001652) (lf 135804250415315) (lf 135804250415315)) (node (lf 1657386792662138960) (lf 1044943972181000200) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 5972877321) (lf 3506557) (lf 5972877321) (lf 5972877321)) (node (lf 16980091053) (lf 8265006123018195828766) (lf 16980091053) (lf 16980091053)) (node (lf 1843421) (lf 8265105227498765598796) (lf 1843421) (lf 1843421)) (node (lf 16712130743) (lf 1044943972181000206) (lf 16712130743) (lf 16712130743))) (node (node (lf 127005875298439) (lf 963864884028997667) (lf 127005875298439) (lf 127005875298439)) (node (lf 127007083520135) (lf 8855401018067335692328) (lf 127007083520135) (lf 127007083520135)) (node (lf 7315693605) (lf 1107970730551590934) (lf 7315693605) (lf 7315693605)) (node (lf 1139544861982818492) (lf 1071957877390688292) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 1071961176664260774) (lf 1116992771199623222) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1062970472097464516) (lf 9297969756748374245422) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7315742763) (lf 1044953869060997208) (lf 7315742763) (lf 7315742763)) (node (lf 3473695) (lf 1062968271664152664) (lf 3473695) (lf 3473695)))) (node (node (node (lf 25840603750411) (lf 3440987) (lf 25840603750411) (lf 25840603750411)) (node (lf 136901614297269) (lf 6641584558137745408030) (lf 136901614297269) (lf 136901614297269)) (node (lf 6510288983) (lf 8855355989767643299894) (lf 6510288983) (lf 6510288983)) (node (lf 16577896691) (lf 140753461166088) (lf 16577896691) (lf 16577896691))) (node (node (lf 1288081174635470870) (lf 864777994370547742) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1564847) (lf 8855401012569777553438) (lf 1564847) (lf 1564847)) (node (lf 14967038111) (lf 9150666047623862812768) (lf 14967038111) (lf 14967038111)) (node (lf 13872496543863466164312) (lf 738671708118220820) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 15637749927) (lf 878307492130979886) (lf 15637749927) (lf 15637749927)) (node (lf 48933166964745) (lf 9297942734051098345516) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449944167) (lf 972868789379727398) (lf 7449944167) (lf 7449944167)) (node (lf 17249018081) (lf 8560262117887677497380) (lf 17249018081) (lf 17249018081))) (node (node (lf 1466419) (lf 1008913531800387648) (lf 1466419) (lf 1466419)) (node (lf 7583965261) (lf 8265042160611307880494) (lf 7583965261) (lf 7583965261)) (node (lf 68727060930637) (lf 140753863925876) (lf 68727060930637) (lf 68727060930637)) (node (lf 3457325) (lf 891820483728162884) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309875) (lf 1153030369411907652) (lf 77978150488493595035746308)) (node (lf 12282405043) (lf 1116998268757762112) (lf 12282405043) (lf 12282405043)) (node (lf 62127843418185) (lf 8265060175009817395246) (lf 62127843418185) (lf 62127843418185)) (node (lf 68726792233005) (lf 90162369511432) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3154239495) (lf 3375457) (lf 3154239495) (lf 3154239495)) (node (lf 136901614280873) (lf 8264898036627138740254) (lf 136901614280873) (lf 136901614280873)) (node (lf 6510288969) (lf 9150548930943806783542) (lf 6510288969) (lf 6510288969)) (node (lf 2007157) (lf 90165322481676) (lf 2007157) (lf 2007157))) (node (node (lf 1843359) (lf 918821190502735902) (lf 1843359) (lf 1843359)) (node (lf 175926223028284) (lf 9298167906335885885470) (lf 175926223028284) (lf 175926223028284)) (node (lf 1585320401457348696) (lf 10401988616) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141303956300021) (lf 101165002522644) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 15637881001) (lf 963865983540813870) (lf 15637881001) (lf 15637881001)) (node (lf 57730333745221) (lf 8264952087519248678956) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449927719) (lf 107764488822852) (lf 7449927719) (lf 7449927719)) (node (lf 141304224751857) (lf 9076861023945032040484) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 872488965) (lf 3350935) (lf 1062958370958999622) (lf 872488965)) (node (lf 99517816152213) (lf 1135017068199903304) (lf 99517816152213) (lf 99517816152213)) (node (lf 14161584277) (lf 8264961099116549947444) (lf 14161584277) (lf 14161584277)) (node (lf 9298240007368016167116) (lf 90165322481672) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 3556941829) (lf 3244397) (lf 3556941829) (lf 3556941829)) (node (lf 11585104751533025017898) (lf 7084333437505344225310) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 761939) (lf 9150503900445091135552) (lf 761939) (lf 761939)) (node (lf 16443662517) (lf 17180524556) (lf 16443662517) (lf 16443662517))) (node (node (lf 88253503491431971867082756) (lf 1135014319085289502) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 581699) (lf 9150368779262130241576) (lf 581699) (lf 581699)) (node (lf 942187) (lf 17181138952) (lf 942187) (lf 942187)) (node (lf 141303956185273) (lf 101165136740374) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 59926403964941) (lf 918833290969448500) (lf 59926403964941) (lf 59926403964941)) (node (lf 118760746303684) (lf 7527172396562072010796) (lf 118760746303684) (lf 118760746303684)) (node (lf 66528037642343) (lf 1044942873944719428) (lf 66528037642343) (lf 66528037642343)) (node (lf 3482023) (lf 140748629082150) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1543577607) (lf 3260743) (lf 1062977062656868432) (lf 1543577607)) (node (lf 9002857885867424645268) (lf 1008923977362178134) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426915254343) (lf 8265060178308352278580) (lf 65426915254343) (lf 65426915254343)) (node (lf 16040911023) (lf 129754720993288) (lf 16040911023) (lf 16040911023))) (node (node (lf 118208171532423) (lf 3408249) (lf 118208171532423) (lf 118208171532423)) (node (lf 8389140541) (lf 9297969747952281223198) (lf 8389140541) (lf 8389140541)) (node (lf 1728715) (lf 9298077857433082495048) (lf 1728715) (lf 1728715)) (node (lf 66528440148023) (lf 1044926379994693646) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 56628003282983) (lf 1134999476013858856) (lf 56628003282983) (lf 56628003282983)) (node (lf 15369609413) (lf 9298023796645367906344) (lf 15369609413) (lf 15369609413)) (node (lf 1925283) (lf 972862741596012564) (lf 1925283) (lf 1925283)) (node (lf 14020088513050138345532) (lf 828753601907441700) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 61026049777679) (lf 918834390481076278) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551661581) (lf 9150666019036560490540) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905372803241) (lf 1098987168984891462) (lf 136905372803241) (lf 136905372803241)) (node (lf 3490073) (lf 1062958376059502662) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9740205152082650513412) (lf 3162451) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 135801968418967) (lf 1135030264486920288) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116164759) (lf 7896071254737473241142) (lf 135804116164759) (lf 135804116164759)) (node (lf 141303419363561) (lf 129749620490248) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 153937533632520) (lf 756694358199435294) (lf 153937533632520) (lf 153937533632520)) (node (lf 4362592287) (lf 7896107270340352737310) (lf 4362592287) (lf 4362592287)) (node (lf 16980353229) (lf 9150593979034708475980) (lf 16980353229) (lf 16980353229)) (node (lf 135805995245751) (lf 17180524558) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 8486322024707295297670) (lf 1008900880973979692) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466154191170060422) (lf 9150666016837537234984) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443580645) (lf 90170356006948) (lf 16443580645) (lf 16443580645)) (node (lf 17248936127) (lf 891802891542118436) (lf 17248936127) (lf 17248936127))) (node (node (lf 1581231) (lf 900827140743299136) (lf 1581231) (lf 1581231)) (node (lf 5033746447) (lf 9150404811357684154414) (lf 5033746447) (lf 5033746447)) (node (lf 16040943819) (lf 1108004263844298840) (lf 16040943819) (lf 16040943819)) (node (lf 3227941) (lf 1062977067757174888) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335429) (lf 3473717) (lf 1071964470836330564) (lf 1335429)) (node (lf 16308953267) (lf 1135014321366990912) (lf 16308953267) (lf 16308953267)) (node (lf 1728595) (lf 8265105211006091182126) (lf 1728595) (lf 1728595)) (node (lf 132507057873101) (lf 5368823816) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3422724115) (lf 3490145) (lf 3422724115) (lf 3422724115)) (node (lf 1116994424628740264) (lf 6420241643651337650206) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 15101272279) (lf 9150666024534118629430) (lf 15101272279) (lf 15101272279)) (node (lf 68727597867061) (lf 91264834125836) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 303139) (lf 963857187447791646) (lf 303139) (lf 303139)) (node (lf 12953575609) (lf 7084324435803647606824) (lf 12953575609) (lf 12953575609)) (node (lf 15101321433) (lf 91269867290632) (lf 15101321433) (lf 15101321433)) (node (lf 141303956300009) (lf 972858889278717972) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 3154468875) (lf 1080959579020197934) (lf 3154468875) (lf 3154468875)) (node (lf 48933703852041) (lf 7527091331768779194412) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040927463) (lf 127555698122856) (lf 16040927463) (lf 16040927463)) (node (lf 141304224686273) (lf 882806693175001126) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1409392645) (lf 3473729) (lf 8781623065464292442182) (lf 1409392645)) (node (lf 134702859493557) (lf 963882483530252364) (lf 134702859493557) (lf 134702859493557)) (node (lf 14564237461) (lf 7527136372163099492404) (lf 14564237461) (lf 14564237461)) (node (lf 9298226494919463764140) (lf 140748494503944) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1237015) (lf 3457393) (lf 1237015) (lf 1237015)) (node (lf 1548443) (lf 8264925058224903012382) (lf 1548443) (lf 1548443)) (node (lf 778315) (lf 9150548936441364922432) (lf 778315) (lf 778315)) (node (lf 16712114405) (lf 140753863868428) (lf 16712114405) (lf 16712114405))) (node (node (lf 99517413531813) (lf 864783498371137576) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630403) (lf 7896017203845363302440) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 12349300750) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445854497302812360888) (lf 882787995705966614) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 11068532857727317475340) (lf 963869282075697204) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 127557845983428) (lf 9298059827641410191404) (lf 127557845983428) (lf 127557845983428)) (node (lf 62129453998121) (lf 1107993268728021060) (lf 62129453998121) (lf 62129453998121)) (node (lf 3178761) (lf 1153049059096592422) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617368583) (lf 3424585) (lf 1108015258624950352) (lf 2617368583)) (node (lf 11437260579116744491030) (lf 1117010366271782998) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 65426780905495) (lf 8265105214304626065460) (lf 65426780905495) (lf 65426780905495)) (node (lf 62129856946257) (lf 107757508788232) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 963857191810515078) (lf 3187075) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 499757) (lf 8264961087021922041886) (lf 499757) (lf 499757)) (node (lf 1810525) (lf 9298122893429356281928) (lf 1810525) (lf 1810525)) (node (lf 113038991888536552793096246) (lf 118759604551694) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 56628003266567) (lf 819749694678155308) (lf 56628003266567) (lf 56628003266567)) (node (lf 5839069255) (lf 9150485872852442087464) (lf 5839069255) (lf 5839069255)) (node (lf 1876069) (lf 882790749182656534) (lf 1876069) (lf 1876069)) (node (lf 141304224653533) (lf 8707610890496253411364) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 11142328850567594852366) (lf 1008906378532012067) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100344827939107644646129676) (lf 7084360467899201519662) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9150666052579048063144) (lf 118757658394704) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3440925) (lf 127555697705040) (lf 3440925) (lf 3440925)))) (node (node (node (lf 111062084173963) (lf 3424599) (lf 111062084173963) (lf 111062084173963)) (node (lf 9076653869361651925158) (lf 1135039055815114819) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571222) (lf 9298023804341949300790) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16175177961) (lf 140751984590856) (lf 16175177961) (lf 16175177961))) (node (node (lf 6241296397) (lf 878296495940796446) (lf 6241296397) (lf 6241296397)) (node (lf 12953575607) (lf 9298059819944828796958) (lf 12953575607) (lf 12953575607)) (node (lf 6510338079) (lf 9298276018015710412876) (lf 6510338079) (lf 6510338079)) (node (lf 135805189939383) (lf 1071984262045827086) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 57727112241161) (lf 1116999921515298860) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933166964805) (lf 6715398563727063498796) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676933) (lf 1071946881670430756) (lf 15906676933) (lf 15906676933)) (node (lf 140753462083774) (lf 972867685371740196) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 16174653609) (lf 918841539252813888) (lf 16174653609) (lf 16174653609)) (node (lf 12322848423588385046542) (lf 7896071250339426730030) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 68727060930667) (lf 140753058881640) (lf 68727060930667) (lf 68727060930667)) (node (lf 3211559) (lf 140753059119208) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335431) (lf 3424567) (lf 8560262135479863541828) (lf 1335431)) (node (lf 64324987412501) (lf 1008916274136809507) (lf 64324987412501) (lf 64324987412501)) (node (lf 1990867) (lf 8855446057362144362542) (lf 1990867) (lf 1990867)) (node (lf 139104396091621) (lf 130849265795080) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12013723795) (lf 3195235) (lf 12013723795) (lf 12013723795)) (node (lf 499763) (lf 7379472335485979164702) (lf 499763) (lf 499763)) (node (lf 136904298930391) (lf 7896107289032050409536) (lf 136904298930391) (lf 136904298930391)) (node (lf 13724918087124272316468) (lf 972885277557686284) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1351843) (lf 1080950779503992862) (lf 1351843) (lf 1351843)) (node (lf 1581245) (lf 8264916056523206393896) (lf 1581245) (lf 1581245)) (node (lf 17248821469) (lf 108859906113544) (lf 17248821469) (lf 17248821469)) (node (lf 136905775456441) (lf 1153049057888632852) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11611234443) (lf 1135002771931029550) (lf 11611234443) (lf 11611234443)) (node (lf 99135164195684672269221896) (lf 9297978762848117375020) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577847527) (lf 135252279517302) (lf 16577847527) (lf 16577847527)) (node (lf 3187075) (lf 1044936279760633894) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630683653) (lf 3178821) (lf 9003056051943247773766) (lf 4630683653)) (node (lf 103915996881045) (lf 1080976071694614604) (lf 103915996881045) (lf 103915996881045)) (node (lf 16443285653) (lf 9150449850652492824628) (lf 16443285653) (lf 16443285653)) (node (lf 62129856897071) (lf 972868784883023880) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5838725143) (lf 3228021) (lf 5838725143) (lf 5838725143)) (node (lf 1466539) (lf 6715425577628246376478) (lf 1466539) (lf 1466539)) (node (lf 12765696389844770111562) (lf 9298167925027583557696) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 139104664461493) (lf 747687700647411726) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 6641602578041397330052) (lf 918826693899681832) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681079912863791333380) (lf 8264961092519480180776) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876163) (lf 129752774836238) (lf 1876163) (lf 1876163)) (node (lf 9445854496202495295672) (lf 1044917583902015510) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 15906218155) (lf 1008913530995081268) (lf 15906218155) (lf 15906218155)) (node (lf 13758980235) (lf 9298077842039919706156) (lf 13758980235) (lf 13758980235)) (node (lf 108807751488355205487591464) (lf 108859906195526) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3326217) (lf 891820490707484740) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4765048839) (lf 3457357) (lf 9076861061328427384936) (lf 4765048839)) (node (lf 101717107957927) (lf 1080987063388209187) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511405016791359471638) (lf 8855446060660679245876) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1657386792662171752) (lf 140750642249736) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 7896026205551422750854) (lf 3416479) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16980123837) (lf 7379562407478526738462) (lf 16980123837) (lf 16980123837)) (node (lf 8389369933) (lf 9150666034429723279432) (lf 8389369933) (lf 8389369933)) (node (lf 136905775538359) (lf 107757508788238) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 88859811120685952352403462) (lf 900814488306286627) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821732469624815622) (lf 8855355982071061905448) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258149) (lf 1062934734277804054) (lf 7047258149) (lf 7047258149)) (node (lf 1153060609204256956) (lf 972878685588357156) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 12819226791) (lf 1080963977066709046) (lf 12819226791) (lf 12819226791)) (node (lf 120960038027460) (lf 8264952088618760306734) (lf 120960038027460) (lf 120960038027460)) (node (lf 9150666052578913616040) (lf 17181139024) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3359007) (lf 135252279214160) (lf 3359007) (lf 3359007)))) (node (node (node (lf 5167489029) (lf 3211609) (lf 5167489029) (lf 5167489029)) (node (lf 9076653868811560468630) (lf 1135043458626453624) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 9298059833138968330294) (lf 1777753) (lf 1777753)) (node (lf 1990771) (lf 1071986461069115400) (lf 1990771) (lf 1990771))) (node (node (lf 1302559) (lf 810734798842003486) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 9150503881753393463326) (lf 12819292319) (lf 12819292319)) (node (lf 15101321431) (lf 9150666042126304673878) (lf 15101321431) (lf 15101321431)) (node (lf 66528440393817) (lf 675621313334919188) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 11342766245) (lf 810743601377476654) (lf 11342766245) (lf 11342766245)) (node (lf 57729796874311) (lf 8264925065921484406828) (lf 57729796874311) (lf 57729796874311)) (node (lf 15369543845) (lf 101166211096614) (lf 15369543845) (lf 15369543845)) (node (lf 17249050849) (lf 1098968476817162276) (lf 17249050849) (lf 17249050849))) (node (node (lf 1974441) (lf 1008911876090232867) (lf 1974441) (lf 1974441)) (node (lf 12322920488879004368910) (lf 9298023799943902789678) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 68726792478765) (lf 1099009161364930670) (lf 68726792478765) (lf 68726792478765)) (node (lf 3162411) (lf 140753461772398) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335443) (lf 3391803) (lf 9076861041537218084932) (lf 1335443)) (node (lf 11363716799950764785684) (lf 1080973874818842696) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 14564352197) (lf 9298239972726016966702) (lf 14564352197) (lf 14564352197)) (node (lf 139104127590605) (lf 101165136265224) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 172051) (lf 3309929) (lf 172051) (lf 172051)) (node (lf 516139) (lf 8855211861385427648542) (lf 516139) (lf 516139)) (node (lf 16711885001) (lf 9298059838636526469184) (lf 16711885001) (lf 16711885001)) (node (lf 16712114419) (lf 1044943972181000204) (lf 16712114419) (lf 16712114419))) (node (node (lf 1351717) (lf 1116982328389730334) (lf 1351717) (lf 1351717)) (node (lf 17248559289) (lf 7084333443002902364200) (lf 17248559289) (lf 17248559289)) (node (lf 942181) (lf 129752774836232) (lf 942181) (lf 942181)) (node (lf 141303956283577) (lf 828752501456273430) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 15771984011) (lf 864790095440904244) (lf 15771984011) (lf 15771984011)) (node (lf 128106595147973) (lf 8265006130714777223212) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781927) (lf 107762542051396) (lf 16577781927) (lf 16577781927)) (node (lf 3293443) (lf 8560181054193896308774) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221798021) (lf 3293509) (lf 1044953867785797712) (lf 13221798021)) (node (lf 9002857885867424759972) (lf 1135019264605519939) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098997070428668052) (lf 8265042163909842763828) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16175194347) (lf 108863999754248) (lf 16175194347) (lf 16175194347))) (node (node (lf 100615985488019) (lf 3252619) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548349) (lf 7896017198347805163550) (lf 1548349) (lf 1548349)) (node (lf 1810587) (lf 7896125307828606435400) (lf 1810587) (lf 1810587)) (node (lf 2023543) (lf 1044925280483049486) (lf 2023543) (lf 2023543))) (node (node (lf 8412526040113556504708) (lf 1008898681950724136) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840344261) (lf 7896071247040891846696) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892547) (lf 738675560972320788) (lf 1892547) (lf 1892547)) (node (lf 2072701) (lf 8560262110191096102934) (lf 2072701) (lf 2072701))) (node (node (lf 1062952877763674276) (lf 1135006070465912884) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 59928551710733) (lf 9298122878036193493036) (lf 59928551710733) (lf 59928551710733)) (node (lf 136905372803301) (lf 1044943973456347206) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375385) (lf 140750643200068) (lf 3375385) (lf 3375385)))) (node (node (node (lf 108862792450183) (lf 3408207) (lf 9076897092324469669996) (lf 108862792450183)) (node (lf 101717107859607) (lf 1117015860944044099) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415303) (lf 9298239976024551850036) (lf 135804250415303) (lf 135804250415303)) (node (lf 1657386792527921232) (lf 1071965570347876360) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 5972860937) (lf 3539325) (lf 5972860937) (lf 5972860937)) (node (lf 1135012671898681516) (lf 8855301933377975222302) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 15101305037) (lf 8855401037858544992332) (lf 15101305037) (lf 15101305037)) (node (lf 136905775440087) (lf 140750776483854) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 6715398561535624495238) (lf 963864889196724268) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 127008023044231) (lf 9150548923247225389096) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852564549) (lf 747687708499165220) (lf 7852564549) (lf 7852564549)) (node (lf 17249001711) (lf 140749837729828) (lf 17249001711) (lf 17249001711))) (node (node (lf 11745468585) (lf 1135007172595253302) (lf 11745468585) (lf 11745468585)) (node (lf 129757137707204) (lf 7084369475098456277038) (lf 129757137707204) (lf 129757137707204)) (node (lf 109412288176133265261412394) (lf 1062968269717995608) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3490079) (lf 1071975470918910040) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2080497675) (lf 3473755) (lf 2080497675) (lf 2080497675)) (node (lf 136902151184567) (lf 7084306415907579953182) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426882121) (lf 9150503894947532996662) (lf 66526426882121) (lf 66526426882121)) (node (lf 16443662515) (lf 5368823820) (lf 16443662515) (lf 16443662515))) (node (node (lf 1288081174635470862) (lf 878307491057238046) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1564831) (lf 9150548917749667250206) (lf 1564831) (lf 1564831)) (node (lf 1826975) (lf 9298240000213807661152) (lf 1826975) (lf 1826975)) (node (lf 1693419988264583272) (lf 8781388850795878055956) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 128105521160359) (lf 900815587817930787) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729259986953) (lf 7084360466799689891884) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986815079) (lf 1044926383417786406) (lf 7986815079) (lf 7986815079)) (node (lf 17249018049) (lf 1153040262869221412) (lf 17249018049) (lf 17249018049))) (node (node (lf 3691421747) (lf 1080969474624847936) (lf 3691421747) (lf 3691421747)) (node (lf 6510223433) (lf 8855337970971087274030) (lf 6510223433) (lf 6510223433)) (node (lf 68727060930605) (lf 90162369495048) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359023) (lf 7969885260326791331908) (lf 3359023) (lf 3359023)))))))
set_option maxRecDepth 524288 in
private def p34871 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14bc2ec85db1eea163c324866723430bfc27f876c81171634088804b0e2a022c79191a90f6a468444282490fe205528d4c06701b200b43cccefd085e3d8a045c58d0222012c19384631eaa098c069808b012a3bf401480670f621ed446888850f321fc4003815301023aea5a7cb4f1ede46948ce8f550de6098c0c39192a34316442c68111064e1ec43db87b52342234441388850cd2225c42587f11eea469c2ed86770a5d469e19381110b1a05541ab8249088a1bc25a7cf6f1eaa46748d287170b22098c5a751a18b1a044419387b10f6e1ed44688827110a225c42587f106ae054c22281c123421bc25a7c187169e0e9c2b485cf03f20a428d2cf671ede012c7bc919b2347210c46787af231946862a186770c9214bc2ed8f74a33f43ec8cec0dd1e45466e1938589088e0d5a87bc1d921ed46663878f7aa32f1464251518fa31e128a8cac0df1df9464e18d8290a323130c1ea518f8a323dea8c6d17f00cd462e2a885b4a3130c942af8338a30f1d7c7bd44738c8a1532238c471098211ca869c05d21a5461620a846ea3070934029518186d60e742da85551ec545fe01580271d0d45f62c4844f06ad09d644287b484e709cc1588274a2f7159c39185d2a2f30134034800680a7044402951778c921dec3b6517588c20d9a8b9c00d00120332386c009019d014e2c1805302a90d8633e870d0de1091e1978360826304c40558243848e0aac12150b780ba42da8b8c45f06c145be5c58c3905a22dfa5c5c2c705820b0c5c5516d8972035617c876c81a3035400a80d0a2d71b74219516985ce13bc8894631812a02b2316c6310a6618b28b3c2a922cb1ddc3b7516389be0f7a3fec8b10ff945862c085b4a2bf06340e7413f8aee04fa213c4270999457633e85730d79456e17a826ca2b3025406751579f9e3f4c3268fd0a087410c81f864d2081455641388a0a2a715bc8534129821e00c40d4812882cf167c0b34825854e20d441248179196205a8a8c4170d09453e056843c916b234445a514d8236065c011514b9a461bdc68d4ff9802e15327f1cff90df63f8a8a4c7b100cd451e193805706ad22e645588b8a28b1bdc7ed51438232166c2a65141a0ee1eba89fc0670fcb1f9446887b0a0e71ce483946818a9a1a0426647ed864e04443f6884302aa1b1c1ab513d8b1e173a89dc49b0f2544e61728306a26f0b1418348c991b21c043d2c7a5119144d61928336a267233c4215131897e132c1eb512f821e04a23a1c7390e8544b6192855507060cda3f3c7bb0fcd44ae0db82bca25315541c385b4a24f1ae43ac512589fe0bfc3b75113a226141a891c4e3067a0f5a890c4fb0dda1db288fc2eb016a03f288ec2ed011203fa88dc2e521d5446635a86a30a99445e16886070e8d445628491138612444644788911061443e17984f90f0a1db42cb82d709c21d6c2f09100a21713e4885510d89ae17f4839510b8f0a4426179876ea20f1154882d0b30fb5440e273875aa2031d643ad867d0ada15323cdc0070f361e621b4c05b06d143fe369876d09821a123e1c8cb0f850da619784690b3a0da287ec2fd0ee143ee08c825f02fe059287cc557025110ce17c876a884b109421984cca1ef04642ca817d02c543d6367851f0b6943ce2b385cea1e3138c1ed50ef8d661cca876c20704dd43ae1638308a1d3025406950e7865a045c01f8022a1cb105426647a18f4222ea69ccd390999438e2bb803f06951fae46887e48f47164c86d41d78f461faa037c0ed00dd074e0eb81d3057942ae855833886c70cbc1b150db865e0d92869c32f21b51f5e86987d6a1c30fbc86fc7a70fb943760b3859b0b3e1dc286dc5a106c943662cf8164a1af04640b350d5812a033242ec85d21a7238444350d189c610ea867c32f06d1433685a8508a19704642d08166a19317b432d50c78efa1dfc3b98cb6a18b105422047bb917e1eea861c7790eea3292860d0c10eee1e0467650c199ca1dd467450bf91c22172453c8bf114d42f626f83d6a177138416d875aa173234441c50b78b420592435c8e110d521863e688888f4f1e9c43047fb91ae1fea85ac8d5111121ce4488872a1671e9443750b190e6224440c50af907e22143f450ad89ce0f7243bc83911a221da855c83911a22272854c68f059a1d12853c5e10c51429640688cb11b1175e2c885cc8bab175429885d6a1471ea446e50a1a11217fc46d865b115f1e9c4575089859e422284cc2cb2131427e08d811d0579427616e86250eb9426e2d6865ca0f31ce483c50998e72136c3478744a12f0b8c83d47f790561f3646b87cc8f2f41f418241938f2e1fdc0c95095858e0b0c5d75093843e20ac405c8d7101542461988333099941c6838865ea11f0274343843ca11b0cbc2cc908b80b60d92844c4db0bfe1d1a843c207210b065416c82bca107136c0795081813a038a83fc7390d1e0c143a1907d91aa20aa3d6c7ad10d6115283dc1ff04a141e626d8744a0ef233c3f64833860a1eae3d58832900b1eac40248958f2e22542974801916220023ffc8e10ffd41d620a843ca0e7196c3a39071915a235646b88d4a0df20a43efc8e10fad1f4e44887de8f531ea43e9506d88060c36276850886170c3414a830aa0d7135416280f2a0d313bc17380fca0cf18e432e5065876a0f52286c40307f633aa285c50d094a142a831c2e30615) (ReplayFast.packedGroup 6 0x81c124825d235608b415e91c902ae47143f751c99ee207040e38f750b1e19a42f48648a357163408883272392055c3f788d110720fac7ba858f0cd2173c2a78569235547260e081c71eea163c33485cf03f6159c8bec2d9048944ae7b78f6723360fac7bc8f750b2219a489542f180be076e71380591e46473c75d80591e463d540bf85951ece010c00b87990e56036477e81db064e0984112cf7922fa471442241db9ace0a3c1488161044a08b417882bd03b60fac7ba51c591a220e48e1c8bb235947062a186488117022c7134443823242da21fc43f0976110a8dfc6cd0d2d469e2998648a34b16442e75193898e130c23548bb885e10c445d8f62a2f308b4149517584c60a4289dc22d044a0af2895c5cf0baa15a41d350fb830e45e2743c593065e0e848ba48438a7e1504011452384b20af2058c5692391022e7b8808b239a02c40b4854f0a46164c5a791a50b9d148e4218f79016243ec7a58f55009205a428e8f670a463a1c2c78f7523a205a47aa85230cde17541d18f630abe3ddc7bd831d2275148e7bc80490a9e148c28e8f730ab2156c7bb8f6323a6163c7ba842d1ede466c42488850fe247041249192917b08d4147484381623d540b4854f0a3a164445e85cf0ba63dcc33986690ab2156c7bb8f6307460e7c7b78f6710860d8427d9109052143ee05881690a9e16542e785d31eaa43ec791912b234b3d8c2ad91c31ee544ae1d191ce8163473405848bb8abe3dda224c6d30a9902c605891cb08911fb60be88ba889302c4291851d1ece012c22485950b1e16447a58f751ef246943cc80670f6a1ebc44288cf0fe21fb40a986391eaa061c3378b66889302c42a78f55030e22ea1b2c66122fd02c67b9855b1ec60cb4058859306c902c67b9855b1ec615647bb8f670162164421691a48163012c7b9855b1ec615647bb842d1ede46343db88271096466c7bc867d0a4214743db87b5104e221442587f106ae469c2228449237e3d2a045cf710162022a2c4c39f0ba102c68e680b10aca05a42c485932389162605888bd1ef205a47b3804b0b123a1c29d85950b1e3d2c7ba8f55225647467b7919b109222143f89193022209248e0512b82d23d548c9866f0baa0e8c7b1879902223de42c4804b064e15946b3824923a2070417a81570fde1fcc46888271072212c19b917d077a3c8c3158259037a44aa8e8d1d11ef5475646888970a5d1b462c4832722fa113c42486d1110a230a8e8cd67063a07ec14981bd036e467e10382f9057944ee3a5913a9d0f15940b491c4917b15940b48591117719bc2e747a182320592058d1cd01611b363d0883e8c77233c45e40b18162164c0b4863b1ede2d3c7b1802d1d0e3de48cf8f4b1eaa1b348e885cf0ace3ddc37b8679231220fc44288bb0d2e084c14746cd9ef2162c7b7824923a2173c2b38f770dee19e48c4883f110a230c366519f816218ec8cf4e8782d23dbc7aa80dd1e46098c8c94b4f8b260e7c2b485d28c772d3c058d1cd1ece012c1938f7302d23d5431d8f4b02221634058858f0b223dd47bc85db00c6464c7438f6f2336037c4228efd11a20c6c44b82930a5e08d433c8f769d0f3a1c7b951c182ae071c75d4e878b1e47448ea8f631eea09247bd85db0b1a0444193831d238220fc44288a90fe2055c74381c10c720f1c0fd81a30c1147561d19179a3a21752058c1690c763d2c2c680b11ede464c421c04b0492037406f8f231dfa098c18d8f790526466c223823510923ddc44286f70cf2230c36740b1a3263dcc3cc863b1e961634088804b064e09240588f7923a614cc2b485671ec63ddc33c9179107e221444d87f10a5e055c2ed8842a2f30c9c8e08f7290873dd40e086690c9102c63cc858d0222012c19382631e463a1c8e985691ec60f1c19b8837119e1e544218357016245e475d51d38b9e47463398f7a8c77012c19381190b2a43ec0b28f2304c23de48be884511a220e431d91cf81ba3dba31dc3270f3203648d68efc81173dc4045863b239647368de8f54a3973d5433785930aca472a8e4c39f0b99471e1308164a33300b419c463b81163dc48e38f4b0c7646c48cc91a4a2ff1784324463b9ece45fc2c6811100960c9c03387b10f6e1ed44688827110a225c42587f106ae46bc0a981c123923de4364852f0bb218ec7ba86610b1e19228e4c58d0222054c0e083272391471e7b88595238e3d5439590fb233a3dba8e3cf710b2a022c2b291c71ea9472e0c385cea39316448d385430cee14bc31d8f750cc219228e3c17f238b173c8e1c66d1ef546fe378826b1e45022e7b88f73011646fc7a58049231a1ec446888390f460e7c7b18325005a470619b83c71d0d46fe5a7919f9ede164c8cf8f54a37b1c9c7bd51bb8f9a1f628dcc19d05790d961cf8364a36f00b48c44b4f8b260cbc1d0836481173dcc7b88f6701162d3a8dacf7523670fac75d51af822216340aa51a98b2a43ea045c04b0f32019c3db882710960c9c0458f4b23523de48be91af1e4546c63928f7aa35f165487d8f54a35b10bc8d5c3391ec546a60458f4b235209847aa51a98b2a04640be81648117012c3cc80670f6a22143f887b7104e212c19381110b1a022c7bc917d02aa3c8c12491a88f3300b40148798a3533de42c68111064e1ec43db87b511a2209c442889710961fc41ab815502a6111436481c101a2)) (q (ReplayFast.packedGroup 6 0x1e54003479f8f3e001a791c5430c513bf62cc82469c4f015c8d7413f822e04fa094c55d0251359e27c916691a313d488e409b81d6026a0d0c11b0341058e08c816282c304640b043bb86620eea09ec117027904e608b81388277045c09d415f8232057a1b3c32f06cd084608e8210826f045c09b410381d2040a462c2d320f10d2e196834a8117016404548c38b3a46aa45dc0592351228617c9120912f0174865487d865a438a424c4e72139211602880571d6d20e615b82b304dd2076011853f02c51fce20a846a8fe3166486d47b58bc2189a361c2f5210d16de18a917884d70edc1ed415589f643f2045c11904d64362031ce2702aa05a47aa8063009621f47b340638116389c0aa816f1e963d540b4806323623c8c8e78e27011605547aa8d6702d205bc7a5806300ba16840b2831323623c8c19780d91dfa08b41498493093e0d9a112c7290521018e0458e271ece05540b78f4b02323d540b4806304be016487a815e80c7389c79191cf0116389c0aa816f1e963c8c2db8efd1ece0dfc1938f5502d2018c18d822504c21c641484635823209842cf816082cb04640b2816304ae074a2dbc0d91c4d10d608c915482ab389c045815507163d8c1c98f6f085e3d54713808b02aa0e4c7b7837f1ece0dac21a84611ef61ca48cb4435903a389a1b0c59d22e10cde02e90da82ab389c2db8f4b0092022c2db8f4b0b0610d40aa83371ede389c36186351dfa1fc47b187b506c11fc604591290f6b227c44287b523191b0e04586f91ef211a48ce45b7886a3d5419b8f6f1c4e05ec8e44339864a155419c443582aa111419b8f6f1c4e022c7b383270b02012c1ab8845109223444428839113e471c7bb80df1dfa022c21b91991ec50d8604591c30b69055619b8f6f1c4e022c7aa8361086a16dc7bc857f0d861fc402d867721d23d2c1248111009205543f98827114247123f8c6c3011616dc7bc857f06c20cdc7b78e271ece012c8cd8849110a227c89491c7237a3d8a361ce27066e46547b7467782f646c22dbc43506c23d5471382630c6a3bf4874804300b601647b38f4b0b6e463231ac3371ede037c7134435886a3c8a2f8c7f7060510d619b8f6f01ba389a1b0cf55066e3dbc713808b0df21bec7bc8f771ef60374791826306c21d7c2ce8f7523663d9a213c435084d16de088808b0b021edc3da8827110a22843f8918b0b6e054c7b9864b0382473219bce270116458419b844508be11847bc8f23008e3d5431a8677239617c233bc249049a3d2c0bd84428c6b022c713833722c2117c7bc84610cee3c8a2f8c57f11890cde8b08e271eaa0cdc024887d02f63d2a19bcf5522c2389c04586351e460cdc36185f11ef215fc855805b011643a4124825f1e9604440aa87f3104e228445d85b48d870cdc713808b0be23de437a8f77086242aa2f8c33722c218d4791805b1eaa389c13190e921550cde8b086351e46016c7aa8e2701161ec43db87b52346234441388851e96225c41c88a10fe204442c18155049243a477e802921163de47b8808b0d861bd47bd8f7723b2022c1928555066e14bc2d983bd0bb2192c2f88f730ada230a845c08b0b3a46ac1b0839d1eee3d8c2a9883f864a0ce231ac08b21163d2c2c186351ef2460c3f98827114220fc7b8c5b50aa6476a41fc6351ef2389c04586778dea3ddc06c84311df918d68458f4b1c4e3d548b080d91dfa167438c808b0b06463c1ce8f63064a15540168f710e32022c2c18111235a20fc442889b0fe2054c02982490de2461c33b8f750c6a14ba845ce271eaa4584197811900ba16840bd8367216e0e7406c82611ec63bf47bc802d2115468e3d888d1107245841978e27011601742d08367073a3d8c19291998aaa46628c0c11102a94586713808b1ece0c9c2c0804b23464582855d0ab1df945867b391d123ae3d9c8da8f7901161edc41388a1230245848edcf770aaa47662168f62a3af46d47bc808b0b4a1bcc37a8f7b1eee1464251842d075146d67b391872369474e0ec8166a3a3389c025918ca39b18e47ba859722fd468e22291a306ad472e41387b72319059e02c811904d6059a87ac1d92369231645088c521e947268d8919ca38f154c37d9160a38b44a42da8f632387154c8dec4371eed46c608c91b090fb01248de81191e9521be25b886f119621f28dec049008e3d2c79191b184be42da8c0c5530dea45828aac59f238d42ae0148066a117022c2bf839d1ec60c941b5843123863ddc41f86f5110a227c8c04f71811610bc45d8f630b660c9401690aa91871d2c31342f18f6e45542d941dba2aa1eda045c1db01160dac7b88593065e422c7138f551ee20bc44614e8780b63a1a211c4230999422e8458f22a3570cbc02d846906cd44ae271843ca1f719a42e841db9ece022c0ed88c323623dc275dc55f0d2d230e7aa8f7101160dac87d481d9dfa036479141db9ede0df4713415791c22074153408b9ee2022c0ab805b1e46389c7aa81db05e31cac8e741db9eaa389c02d8f23239e0e8487d40b18b2602c20abcf711eaa46f47b8808b1ece076c7a5858d1c4e3d5402182f11d76061c0ab8f6f2256037c4248efd110a0c6c4618293052245d411a82491ef23ddc22386790dee1b3a3ccc53b0b9d055e7b88e270f32022c7aa81db1e963d9c2c682f1030e3aec08883270086359c18d82930522) (ReplayFast.packedGroup 6 0x466219bd16722790c4e33f8210845721b42284165808e166c73c8df303b205940b4816302c2004c00483130cd2415c0b88ff31f0e096c12b822b057a06d42f481a08627011c0ec859b234e011c0ec859b02d2058c00481611cf237cc189905702e23fcc7c3825b04ae4552189c169008e44f48b38ff282cb011c0ec859b1cf2059482b90f702fa19a402c8f45061e44f47f9872b23450c3e0238669234d0596023859b1de639e40b2830f06d60dfc19b903a861f39e419c8eaa82cb011c0ec859b1de605947c3817702c601740e9d03b07c6413a0b2cff30f621fac73c802b110a068c2ab8275113e011c0ec859b1be605ec0b1816100ba096c12b903b06fe16042d9864b0c9207ec2f483130579011e82e8165061e415c8da80471f0e161c2ab857d03a616ca2c3d1b51d56059473c889f04ea3bcc19cc027008a019a0e9c651209d011e73c905d02ca011c7d88049236a3aac2c38ef2808f46740238f451be601640bb8339203e00fc0e98ff2a33b39e48ce91b51cf23aac013816500cd011e8da8e791d56009c0b2804700ce3fcc8e28f87061e415c3d890b91d56413c460901f007e39e482e8165236a011c8de855320be153c8e343398f6242e48da8e791d56009c187833920ad471e0c082330279471673c8047236a3aac82e830f20ae05942ab91bd209d470e0138066a37b009c2be865105e30bc403351b5861e415c8d5ce790722413a8d1c0dd20a546660c2856b232b08c409e51838ace1c6c2e6430f861e061c7f9512180b61e8a830c5632269161e2c3802723310c3e82e904f237a3fcc0b2830f20c2459c5a75061a09e3aac73c901f07b20e14890430f861e3e1c827836b1cf23aac01391a302ca417403387b1217241848e1901ea0c3158c470430fa0ba460c8279195203e0c3c8d5856b1cf23aac01391a302ca0f0c03387b103e642e42e791350abe418438d905ea32b46ac2b5905d232a413c8da91c3873e46f61f0903aa36b07cc2e85195a0ba460e2c99182861f0dac8ca830f20a546ce1da85eaa35f164c2e851ad840e09c28d5c56b027600fc80f81391cf23aac01391a302ca3fcc8c3823320be157c41f91a990821edc03351a39cf246760228ef2a2f7164c1cf917aa333071c033918fa282054a187cf6320c1059682e830f231e415c00481691cf205947d8816b1f0e00ec78d91792305465e06f9052a2f339e406c80df1e8a3a1c82941658b2a39e46f991971e8a036406e8ff31e36414c0b2831b0e5645e28cbc8bb1fe5463e73c81711f0e00ec78d91831cf23fcc0b78fb102d246c406c8f44861f0c3c82e51879cf24654829872b231e461c81d51959cf20e3c827518f9cf22d3c80f918d870a413a8c5ce79230f0de4827430f9cf205a46f9918720ae0c3c7c3816b1f623fcc2ca88bb1de63d1406c80dd1e36414c18d872b052608b40b2805d07d640ea187c1690ad604f409d82d91fe606d48c58f451cf237cc11882231e360af406f830f04ba414c3958290a31739e406c8ff304623c6a8c3ce7902d237cc0b781711f623fcc7c381d300ba460e81d83eb1de5074e11581650a6204f409d8223036a074c15e825b02bd08ae0dc822b026d45c61cf834aa2cf1c9c83051618b42058a8aac13d027608ac8a2c1b5057944b63ca91298f7201ea890c3c3169144762ba813ca22f12e4237510f8ad604ea7b8c58f1ee144363d08163027a1b0c09d510b8aee04f287cc577027543d60958f8687bf160c0b7815287b30f6425e83de884710ac21150e98d3a1532871c0f70215437633c91890d9e21ec41e50d98a0e208444450cb840e08f285bc437047d42ae1079150862b08bc18a8292a143122485050a98d6610e2850c47d19ed4276280810aa117163c2b286610b9d42262b285cea10f19a489e507989c21d527bdc599219d3de611a84389eef219c3e54f758152026a460c03311813dce7b98ae7016a31c27b9c0bb016e2b2a7b1c7251ec53dc633385cc9edf138c7b3c43b1ecb131c1eb486590ca20ea7b1c6730ba93d8627f81029eab0edc0374f4b9aca1332470c3c3226922fe45f8f6b07063d8246bc5010945233e3ef80fc86cf16641b348cb8a321c9425148c1878644b245fc37706da3d92458c56f069522ae46a887e9137226c7b483771ef9228e0ec859b02c5226e1c683751ed511ce2cb847282cb05ec0b248998e724432368c7392141015602a86d09123046486e47ed8aca1fb2447c6f52289221608790f891071ce488b4881a21e442a3a4c7390e9104b6087812c824f043c093412b821e04aa19dc32506750546088815086af0c9c1ab41538222054a43fc739211120d639c90a88e8b1ce43a247478e721d1a40dc83510351f8641a87e08fab20d43ea47c9906a1f22411c89110452166448888e904f224442c47c791221f1a3dbc8270f6d1e7e442879e8f7b22143de48579162215a428c8b110a11fd645887f4909f232c427480d91962032410c8d710411e7646b879c90ab235c42a45df91c2177a433c8e110cd204e4708812903f22ac40f487b91562302432c8bf10c9104e46784128f2b233c3ca45df9146177a297c89b0a5d21e644c852e896f220c25b486990fe12da433c879096d208e44084b6904321ec25b441390ce104a40fc86908250a9e41082a6900f208c153479d903e0a9a102c8070409001e3ce80068f2b))) (q (q (ReplayFast.packedGroup 6 0x19a40c3871702ca173c6d4854f11c114766c08027008a48dc74383390f621ebc85c83e31b82147483b9181049248e228ec51d0b06162c6f58df311860e7c4708da89d0f0de41c8838f1b8237ac7438ddea47303ac07483e31b82016c06652379b0235b60b4923702d636446b6856b07ca37c4334913d0e4e37d291bcd8102de37aa432c865226948d60b680629ab3356406e8de0a467136c1698746a2c323446e1d06f060d34c669883e507c6370a33bc6711a76199433886769bdb01748b04d398ffa20ba33bcd391bad168626284c900ba168433b90cf21b60e7421a846e9a730f946fd4d339ade05c46f64d318996131425f84c91a6634e41f08d30a463005c00c858f242148be06d8d088daf16648bf417f8bc2166c15a82b90aca05fc84591430dae09c2916c5650ba148ae36d846aa4530ddc1c18d9aa44f1dcc3ac4da586da36923f2c7e5024d46266d58d93231248246fb48bb917635620bfc11902fe4842912c0e9021548462b282b909921784845854d0e461c5c34247e78fce01ea0bcc2af057216540bc85cf04ea48443d086ad007609f412052238e1e349a910c03d0c61487e13180cca43b037c69f4f7981d612fc2648f790159486e2bf86f90b69486628c831f0215485e3d78066908703ac0768842a42b48546da838f1b7148561bc837d1b9d46a68d491349ae335d438d8d70a427344c01f8d0ca2e7097c8b951e789de479a908c0eb01da48422e4c5c90751484609d81170a6e008a907c2e7060d4836249846aa41702dc07d512789ca0b6c8935209846604e2903c07901e9481630786190a99480e199832f08d947be1fd84d100f203d42c091eea40315bc2b68438a3ff134c8b351fd860e47ee40b882ca3f3179c26651f789aa227a8fac6b3087d419606080c7004516ee30d84e7082a124419e85bb0872419488c51f3882a124421d51f1865a0cc41ea51ef89a20f328f6c6170c1a15328f5c6a50d6e15328f4c3af074e164c86745bb8b760d641d251e781fe06ce3eb8506835f06cc14c81aea3cb402c73283732049478e1c283831ce9461e80a8e57072240727c0c739230d3d3e16191a29c5b38b47c0816f1e9d478617e91df8db6477627d876ca3b7186c1ea51d98f021d0e3218742a30f461c3a3474385fa1dba10ec68f05a217fc3a188d911b620343fe821ca3af1ffc0e4459f8b3e05828e8c4d31069473e20e809aa39b0b5c3ad51cb831a050c0e551c9831a02240e751c78ae204ea8e2c0890b0f073c2c383f29e8b02747a251c189ae1d1a464c8c911891fe60ab87f9035946d63e981cea35715c409c48038dba1db23e9c7d31005087609081ad054608728d1c18d0361220e26b8882879b0ecc1e6519d8f124666356875882b7056c8ad51978f3e14ba827c4e105ba13e43bb82f90eb61db43b78613209d407e16e901ea31b081c12050b18d5642c28c5c4c307b5461e41188dca2f31e5c3a25167860a455683e8746a26710f487ac4c707b542c616e8789214b13843ac43e987d20f2282fc3b30791209e16688270e89417640b87daa03f138480f50578b360582829c3fd20cd413e2cb9100a0771eac466501f8f1a3bca7f9c4f5011204027d8c12f047d3e1e20a846c9e8b1a1c1204f1b87660fca779c61d0eb53aae02d90d49cf3437c1f94b258b3a091a44fc0a501e5209e852821e900f105421c442188421332400c34f08b11e8e05d82508b67163c2e845898b2a05822c3c80510c50cde19b80e08b03215c3e843e9904e23721efc57502710d8e1dd84cc86af0cd41e443378f9a1f02187c43d08720a3e01e88b084eb15ac09c41db81122c920e2c05b06c505962b4858882a3073c4008806811f13e43b640479cf205947d8808f008e05ac0ed803b1f0d011e7f983371cf23bcc02281c5203e00b40338275113e1ebc83b81651f62011c8c0824902a2415c2aa85b50de60a3c18d828c851f3fcc19b8e791de601140e2901f005a019c3d887eb011e084c11890f482a305947d88e791de6011419b81c5203e00b403387af20ee011c8c082491fe61ec43f590b9011e15f40a881871f0e0a3c2b182130255011e7f983371cf23bcc02281c5203e00b403387b10fd642e404781651f6214742c190570afa3e1c0958213008e05440c3828e82a339e401687232312417a023c51d1cf2071480f802d066e3bcc02280670f621fac7f9808f02ca3ec42c190570afa3e1c89781a30af61ebc83b8047049205440e08669030e07ec187827f0b9d0cde0e2901f231a39e20e2c1c51d55076e04781651f6239e40b5816f1f0e3fcc8cc9056838b023c0b28fb11de639e40e2905702de160c21b905f0aa60cdc82983930df60ce40ed85b4866f10bc04741d38a7a47020e2cef303a6023c1cf842f20a639e43d1805b01ba3d12047c08f1fe506160148389107d023e78d8e79232e39e406c8ef3030a415c73c8029008a05947d8816f2356019c3d7907707be04442c1847723020714047903b008e16647a2805b08c2433a047c029008a019c3d791330f620c9c1ab83e901021e6c0468091011e09448588454830b39e48bc903b02ca3ec40c28f8702d600a47798045030e462c0339187008e19a43d890b91de6074c73c8029066e153c2b48580866f011c2c7913d0ba21c8c1cf905f2312407a0c2c0470ad6061433483368b0320fc80f457d8076) (ReplayFast.packedGroup 6 0x17843378565055e0ae408b88e1037600ec00881390c5248448f58240808305e40c28565008205a46b78de11bf223840dd87991b26009409c8dab2412084c1c48df7231219e437b8dd282f305e40b4817f008237840c280dd1176364a0bfc5951146076400c805902fe05820bcc169049a23843cc8009226205e2126c56502d219bc0c2824d01163604020844a849b09342b281690cde16542e789cd0996131425f84c90c7634b436783eb1e951b3e6b985850de60dac2ca832f00ba0e7c86787af1ac6111401290dd1ae118ee262824d0aca05a433785950b9e1bcc4e6836b030a010426480e9005618ec197805d073e433c3d7844508de45cc6cb8d870b0a43746ca871b1b3118ee02080eb098a1324074846b0c760164067463b8aca05a433785950b9e01040c284c5097e03a422587270636146c085444b88963532126c169049216540b081d90f4201640c2866f0aca01046ac859502d20924221824d0b9d112e06e8d8c849b09341f58d2f0e4e34ea126cd890e4e372a0c2c66f0aca05a40c285950b9e34cc2b281690cde06142ca85cf0de627341b580411a361314264824d1a16016404590f70f42349469082490b0a112c222846b065e0e7c3d78d13004a15f686e8d230e36349a225cd070b2a433c68a844721ee34842c286f31a2a01448cd884710f6349c367871b0cf2348a126c169030a1654683824d0886058468a81d907d63482126c169015e159433781850b2a173c15a82b9244609c20c2c0411a3615f4685922f0afa342c68780411a3619bc2b28169098a0ad415c84c90c7619dc6c0846f04ee34942c5824d089606144e592310ee106160b4866f0aca36046928041004a00f468981850e46321c45e914a8afb343c0b486fb0afa19dc31dc03b11c115f6020866f0aca05a407584c5099203a46c0857d1a4a34342c58d35049218ec6898f79030a00e400480cf088a11ac2c985cf0e471bcc39190dd1a4518ee12481690aca3604692858b0afa343468d80eb007a34240568d232296084c2b086790d2e22cc31d827d0d9e02c42238d149a6b131426480e921aa034402d846a8df701040b484bf09921bec3cc86771a1210f2699c7271a4d34260b4872322f6422c69a4799807e238237dc041097e132421d443582d20abc15c8677048206ec13a41858082346c0b4836b06de355c68a40d7808e01040b480eb01d21e64699811f0ae223840dd803b2412002401281390426035c0c292131a3a346c6848d230aaa0e1c41f86fb107a22e406d8ebb1a1619e490f8d24830b061421a80df1a9110d60b780df1a8106166ed816f1af9035e0238d330ae205a40dd813904261e64904804111c200fc01d800901ae10d46a58d471aaa353c69e8d531aba356c37c8555030a19e48df4d4781ba03646a34d4b9a36342406d8d0a9a6705a46d28d331a0e352c4518d2107ca34626a5cda51a6601746a1cd151a0e0f8c68c4d3f8cca3702699c16900821e646d280d71afe34cc06e8dda81af03ac26284c901d20164045825f236211ac06b4d33808205c46b48da50f3234fc90e832d1ad2046407580ed007a008c02c8d329a7f05c46b48da501be34fc6b480e91ef245cc699c0dd1a951e663cc8d6b1a211e66020816911c200ec6888d4301be3632020c16909960abc25f82b9008234cc2b888e1037600ec01f813907ae09043cc8d771af51e663378d6d0e421e626bdcda91a2135de699816911c2002402088a31b26362c1f28d2e9aeb346468383e51a4105e60dd85710cde05e43164d33808234440b480410cee35ac2b2866f0b2a173c3928d988cef35dc68840418cee05a4020800911c234cc2b2872b0b9e165428e85a11a4d34ce0b48041001223846d2805d1b8214746994d6f9b0605ac6b74d3780c605ac6bd45a19aea05ac6c2404182d203ac15784bf01da34dc02081bb21ce482489886770c5a14743ac40419a6e05a415784bf0b4219bc39585d50b9e0e8c29d88432262189c020851d1acb10c43ac45a182d2369445185a10a3a36940b48ded1a65168628e8da502d2228c6ef85a11a6534d66988d189a67349c6998d6507d634d26efc1eb03c634dc26584bf1bbe34ac1eb862a9bbf07ac0f182af097e44c431687590862010269bc1690a6214cc2b785650ae244c46d2816303d614740f18d369b4b357c6d28d1c9bab1bb413b4dd38d9a3aea69acd3502e234b26e0c59b03b245fa6bfcd5502e2352a6b2cdbd02e235926bbcd7702d635826b5cd8f02e235826afcd5f1afe05ac6b54d5f82de05c46af4da99b1e05bc6bb4da59a1e05b46864d919b22374a4e6c66f0b2a48b24e5c0eb01da272c4e680229b2336946de4d818e2e46926b6c66f0aca18aa6abc66f0aca46ba69bc2af097e18b4315856d0eb134ae07580ed0a8a151c0114d1f8b2e1922470c1bb238d011e6ea80471a551ebe07580ed02320174011451d81d248620bdd13f225d011e0238d3680a705ac03340479a3e3644023817b00a50ce602c825f02bd05ee0bd81d91bda0f8c6e040479b0235b4023405387ca37c2023c3e51be2014c19c9141008d014e26584bf07b60dac1bc8391070a0e3c6e08deb1b52377c2b4917100120d9c33484930161011e0228d8107ca37c428e8d57004e0ce43d890b907c63704470918100a6162c6f580470f5e3642470c24d008e1d7c6fa47af8b32)) (q (ReplayFast.packedGroup 6 0x46fe27e80c9020546f631c8d5c835736640d551b78fa607220d7c7d10ffa06ba8dac0af01c546c627f90909c77163c71d472389e61c8a8d7d1a1224a13fc2cb8f44a34f16b47cb51a585b21adc3108756a33716542e7518985a6420a350c41b0daa1a846bb5183811634d28c0d1251a6a1c4c3c9517b86e239628b9c20704d942be16990ae9bd70b4c26d8deaa27b44f42e78e3b8b221dc2717ce2f1c7545c62e7913d0b221daa8b2c6331e95452e2d5865c866f0b4c19b9082844f089c15e514590261f2a8a0c1431c6144fe10386dd04dd44ce2fe8ca2a20f415c2cf876aa1f3027412250f78dba468286ec2fb2109433637080c904e142e605a8250912f16c42458e6d0ce639ba238c4d7078a1d1a0afc59f112e057c02c84709c5f38bc0b68e74a15f420c4628d59813a356283fc4e3226541de0e482a3049d224627f82ff112137e66fc8c8ca0c30b1c3a24ff98dda1dc27f1c82906153f8616c8d0b04793ec632390fc9ef31dcc36e916d0eb104ce358813304851476892863f0a393d862b882449e9f16ac3824f4b8d7e1dc27a2d09122013aee15981be9d0f186c8814df996ca050c60d4df78c6637d635f8d349a2312ec6884df3823a35aa6f8c643224937ae3a390a30b09378625c918a9bbf066415e4dd38bfe37060c681ac9b7317c48414db58ef645aa6d5c37f1f9d36a60fe81569b43136c16980f3214623126cdcf4f1b331ff43e84d97867a47ca6cac05902c5364e172911b031a475c4144d9189ea447a6c6c2e71b861b5a6c4c33d07b1361e83780fe9b0b0b941738aae9b0720a46c0c7df11a135fe29891a69123224402c81029afb02ec0714d7b856e0ab411f4d79990602dc5674d7784161a126bac23f048200ec09d4d7392ca25a42a64d718f8e20c252eca5914ba15326b7c5ff176535b610586a121fd055636d81549ad70824011472f8d621cba6b4c4e3067a358e68884389abb234417691b49ab70af46ab84cc9ab31a1c1224d278dd6349a6abc3b5076e06826a9c2e51aa535563fb830a9aa70b8c5f14d4f84160af26a6c5350a621bc26a5cd0b0489352615e909f033215326a3cdc3223d350e91a8fa484470b6411191448037006c0694d419a3e46823e4c7c910e934f615181ca9a6f468468f91249a6b13fc17f87709a67191c2a64d2d844606fa693c6e50a99343624f8d0c9a4b0b8c3cb4d23918a348604e8687087d347631990fc9a3719148d94d1985ee0af268ac0bd09e603f2689c7ab0615344626383d49a1f17f48e04d0d867a10fa685c2b7037d342611381be9a0f07f41204d05872246f2569c2c723fd273616791ee8d9f1b3c6c849cb89e6482a44fc2cb113d1cf616c8fb0862b1c7c18a45df8e7a177a209c32b0825207e195881e840b045410241938226064a460c2cf10f516d616d85b48b0b0b4c2c248bd807241820b2c59302c922ee1c491b686c30cbc1b048b5858e41fa37ccfe30dea1be47f0489d807e43e209fc03f027d221626884090a1121ee26c9206908f135416584890a0e21848fb47ed85a6136c3e688d501e63d1446240d589f203523f5c4df0a351ebe27584d50a0d18ee201863a8f43190c3ccc77b22491c8e88380fc8daf13cc05b80fc8c7711f428545b58d5a1d5a2c2c4db01e915fe31291028afb0bf4321876a88931b64224451d85fe13fc892876d0c82112221ac2ff1ec10f4e171830284ab0f441e984cc84a7095414e825286cb1cec39e8894849b02dc05d8ad28303122c2448483199105fe33286d6804b011c01286711a4d05f60c08240804b00946ba4153867a0eba012c36502fe009468e81531a4a011c2f08041086a15b43a58629037605f468687eb0aae227490d824c886b34640128d1d02a634942bf8d230dea0d9402085530b6a22743f5817d116a42e433c80470bc210d468988c11a0910d62b786290e7e1a4a1b2c17f004a347468c838d049b346c28e8d1082ff054c26282b50ed905f60128d1d0082011c0d181bb1a0a3434018888482a71d7c693405d8d561d62012cd43008e19bc197859302a605f44e6817f00ba1ebc3f681650f420dac69090cf004a1bcc68982490dc2111469285850af9054e6878593008e19bc2b280411a32341c02783e506ca34840e085e1049a10d468683a11a36054c1cf87ef0c76344a0a9c0470cde159402081530b16349468886fb830e360221ac5930b9a436c21a844a8c770e0431d424d8306093231dc03921721fac830863b077a068c6b6436587ca0d9469045638ac636e46da83811b35158e2b18da106ea367a2b1c36f06da373a0c2c56303091b3e9148db506e2367a0c2c039030918ee01c8563225d16866c5851d1bad112e00c8ff8886b131415a82b909921b4c3b691830d09061689a90af225d05e626282b522c9035e86687468083011c06b844b0b42164c0c28179086a010469b863b02d60f846bc463b8996131425f84c907c23d2a2d0c18502f210d433b866f0aca05a42e787270b4110d615a844b008218cc0bc866f0aca05a415d88e1037600ec3cc81390c7610d436785cf050a07740fd46cf8cde1594367463b8aca06ec3cc866f0c761b3e29d91310c5518ee2b281bb02721e6433785cf0d5a44c4316444b82f219bc2b281690b2236042e786770e12238401d8434808305e40b484c5056a0104845824d0cee1c9c3b6424d8b1e) (q (ReplayFast.packedGroup 6 0x4a148d0861125154cce244850aa663186c3ba8754a65f0b5c3c78e86a55b1e2c956532d85fa1daa995c593048d4ca63c39284a36718448d953278c3e1ad43ae532585820c1a73cc0891cf14c8e3bc88a0a64313ac23d8506a37b02248de513f84fa44fa981c2c526051aa616e86a89a37067468d51f7859647da7c0c2c71f01035e26980d6a63f11f44f85317858a4c5a98ece51070639b298dc48908fa2ef221bc23f086e08f298cc2cf01e94c0e1679302903b046440e4b8d91822e3298bc5f101e94c568518882a6270b9c36b405980b2456289bc2e7226d4c46045846a9f4705c40b58fa2833f067c2f54e3d9c7a0dc471f4fbb9f760dcc7e252fba5f2394497d8e6ca61f131c25e843ca61b0b3c079530b85b61d72984c50b22234444185420b84164542983c49f07594c161d4832d067e1532981c2d3174908260068209015248da7bac4191ee94c0603280e4a5d7082c97552ff8716402268cc0e91a314bf616280f4a5f34be480b837320554bee1b88e5aa5f30dfc1c58ffea5ef159c2b5823ea5eb41bc90d52f385b647ac3ae52f19a2a27c2977c8c115293dd61048f74a5db0bb458f41b389de06cc07d52e184624b82975c6a722a14ba6244847d090e3332214c89d087608ec21c4421885210826a4c2d91a914b9e65388c117453ea66378d1519613e5e3e688c09efb408c81f837f1cc53d3627781b301f9361e1738d869c6f349c3b84e319c6e3d340b681711c613d36711816f1e8d38de7ac8f9702d63912714cf7d1c5205b40b88e369c5338a40b78f4c9efb3df4736816b1f514b9615b82ad04894b8e26984d115f14b8643e8233087d4b7e26984d1195135ae84f8d6b05794b765fa8b1f0b622faa96dd07d06154b662778508a2f30b1c8bc52d78a121f5c07f52d585da479a969c2e317cd4b4642c850aa59f122438152cd89d6444a228c4eb08a14b2e23e8489195d006e009801a8d3f152429f86f081f30bb407c469b8d3e1a6a964c8c10fee486a90fc2ff243d4a162729284835f01e430081af118121ee03c860110f54b1e68a8c4ea57f0bb436b528981d24afc08151ab913a46ac1ec5083897e4a240204dd389ca44643ac4d999ba6366484152c5890602dc90c86d6a5871a1c3ac40f98fbe204c0ab80f90386093a92fc4db24be21fa920c5ad1fdd35e69208d78a1730bac85c52c18aca429a95fc267057944ce6599133196d04ce1438132a57b0bfc87b91df01a54ade131828c84cf099c95b4ed189f61dba340d0910d01382e75c8ed102e2382a95dc11d003e005c06782768d5318843548756a5730f7c8d58754a43f03a484f921ea56f025c3418210a0bb0bac82e515b815e456a95ac4db25414ace0b68e64a56313f48c252af96c204845e052ad85ae0172955c2c70e8d4aa61e08cc2a54f167434050b98fb6205c85c52a5831a0b243ce50b983fe42e2951c80b043d08563fd879d042a06b2926cd6f19d22f143008cfe9adf49342fe8d6ea49b49345e0457f85ba15fa950cd55113d47ee1e991fb04a54a7e16e82bc84330864841529d8c26188469351af85fe03a484f91af0eb54a4636d9290a5371b743b851af8c2646ba6bec4831af9204616588091022055c3d484ab113d0a9e05282cb24c2086c25582a68cff19fc35e526185960294930889ea533172c24f8152a503420c462809d25014a5e1668d0ea52b17c444f405d89ca017293bc2a303fa49da949c6870ead4a462499184a51f1b1c84b528d816e038a945c449250f139c94352898bda4732943c61f0d521d527fcc2f91ff143a627391030eb2184430f90e8a50b1aac3aa51bf8ee643da8d1c2f7237d21ee8d18d9910f50a9e40682a6a5070be436e877f0ed94a0634391eea4ff484c3e7527d8ef643da93dc1ff18d149e620c8417042149de1378141039549be937926c8f8f1f1c40841d18ad604f20e6c1d1053e073293ac567087d49ce2f683d8a4e348ec2639122a4df1f5446f90988d5f1abc34f8d32a4db136c44f421984322312935c669224934561758d14a4d3167c82b8770a4cf1b642e852658f9a03ca931c1711fdd442e01f910aa4c31f3c406821aa0bb02f4279825120ba03f292fc8dd0f52227a34dc6af0a991a563ba8df08a3f1a6c28f8694a4bb0b0c0d6417d82fa0912699c6451a65496e0628434a4b3191c69a4d7585b635d43ae525785b61ae492ac4e50eb9494e1a480ab21a10f7627183dd098e1102928cd3504c610d2927c4c1020549363038ce4a4971204072524986b20eb2923c19b1ea949162408caaa48715ac2b38242a48302ec05a8afaa47f150c29d86f0a47b124420a923b867a43420adc0c502b523362b686289037206c466523989f61dc291bc23d241604ea91ac5710c5148c620a849109c60cf421c522f8a7618a2914c0c5017e008a913c4e323dd488e16d86ad244d439627190e4a43f139c8818611235d48760578434a36f050c8db47a38d8e1e8a90dc2c3061148663ed92138f86038a866c2f7219948465188a350045200e17c8802a41708f42ba82409a33081c68c5209831a46f2903c23f057a047c0c581ac8e93135c2fe8748a3ff069c3ce4d75847e15c46ba51f39aae0af20d8cd99036105362b890a6829705340a591969b530ba46d451ef892641d28ebc4fd020509c636e8270a38f41f446248bd878222f28e0c4e307a9) (ReplayFast.packedGroup 6 0x1e5444a80b906aa1b1422c534f865a235491985ed07b207cc4ad534d88ee4d1a9a5c49b24114d268868a34a68f13b4283534589be44d29a1c5110a2e4242904c32d065e0e9a238c2d30f9a2354238858494370fec2018a38920b482450d890509b60cbc1999343268a142c28484e909d6285423586db091228929a2c905065a2224691c7cd11aa348c8c45343a412286c1fd910d142146568ca8438a55f0f0c1e08deaa147428c9195209920a358e196833309ba358c8cac43b228f1a1c04e8da09ac70cb41998d62920b11dc8a38a11232a0b4c39f85450a6e241450f86270bfa201c0238a1b233b14549544905a33a482426e92a70fb2042408389e726262412954c4f921214a9e19683330f9a23548c488c5013a1a1c220519d88ee451c508919509b6286c283919d1111482623b91471422465416984db142a123c50d8507100e222450f919d8f9a23040f98958a32b13c450a848f2329451e8a3913509be46562768a1aa28f136c196913509be286c9398506a26b0cc419683d6a21b0cc419684e307ad406e197832d071e0df47fe4ffb8b2e19948bf4ff78a6214ec315417b809600ac0bd4f65823215342258011221920fe16885ff09a61d1a2adc55b107d38de71b8a890b562a2a71bc5af0b622c226dccdb916c633f42d78cd29b7336e45b085ab169536e62d685b119a135be3ad84e102151e5e16987972465230e0f9889c91771c9c2e7483f806620fa437c03b2329001634b88b3116e22543dd800500f5176e2ed864d0c11219619792a6907f0f1c89a483d88c20712206c3c10ab62194206401380260eea403c4090e2f17f406b47098c9e176c0d486088d9b138c349cf65088103e617382c103fe0c0c07c88288c170b9c27791148b87022490445c185a217fc06b454f89de134c96b452785ea38da096c2db09c2467201ac0350ac204b228fc2d9210a377c32441858a3e149c0c290308a4f0df41c790288a3f39bc73583751cc104960929029200e0e04818418586f24112092c12520360db48224125869a0dd409240398e2e1c3c72587150e1e1c5c7f2818500721c5c387851f1f960e7c461451f8e1e1c5c7ec83e31da9014e015805280731c3c38b87151fca392c01c818581ba3cb201cc70f0e2e3f647df87151fca1c247fd8e4b117621043db81850072147c1b483a688b721bc22d451f8b22230c7e5851f0ba219a41f08ff68a3f012c016816900cd10162c69146830b1c5c3878806824b40541b7902880734aa40c285c30aca17043878039250a2d4201cc70f0e2e15ac7af870f0e121c5c2b58569030a00e40928121030a15a42b2854f0e2e1c2438786f31ff63efc7fa883f107620f445388b90d26149c30583c71d2900e62a786f31ff63efc7af80390a3e1b3441f41858e1e1c5c2b585650ad210146b78fbf1fea3d7c2fe85ff030935be36e870f0e2e15ac2e18f5f1ade31d47cd4d6f8886167c76a8fcb03b20fac7fb4c7582d6392a5b4c2c71b7117c62f8906a8e8345545d44405a55217042df84050e82326a403c7151add1d0638a85690e821c2438b856b0e1e15942e085bf250a201c7f28fbf058e090c04e8b6918ea0f4c3fb918898eb4abc63a86e119954abe36e848118e91d0638a85690b7e17043a08c410e1e1c5c6b747418e1e1c2438b85c10b7e15942029285100e4aa464d8ffb1fea1d0495786dd18e94abe17182cd25294aa638787150e2e15a46b7cfe51f7e2da61c48e4a96234abc62b48078b8615a42df85c10e2e1c2438a8cd916d201947218487090233fc9a48cf8880b15a42b285bf0b821c5c38487150e1e201c58884049ac7137421c4b13813a10fa202d34103e2101466c8baf03ce300c1ec82cf10f6331a202d341080a2c4c08483d91f9a102c2038ce896274d04084848709021b6c67a4405a682042467f84872682042467f8d6319da10140328e6296232c4c58885690aca16fc2e087170e121c5438781f12682358c6b78109249935be21f809d16323f946b78fbf268647041c092a8a687134c284888923231f348c44d6f89d6121c36d8cca96bb079c0d04b19898e12f421c4b159c8e3d6c0b58f989623159438b870f1fea1c3c38a8b150e1217042b28569162217fc0f8919116322eac23e934317512d5e27184389633121c240934317712c5658885bf0b822c4c08485ff0bfa2c540f88487174d2c560f88d6e9627159438b870f1fe92c4638b87150e1e3f92403c5c30ad215942df85c10e2e1c5438793451626464438787150e121c5c2e085bf0aca15a42e1934516262c647f28ff50bfe2d5c0f88b1108f2138c4038b1496af07c458b4b198e1e1c5438487170b8216fc2b285690b864d145898b4d16c23f9423c934316b92c4e0848b57169a2d842438b571626415430381f116312d5e58985fd1fe92c4e5a48b55090e2d5c82a85ff03e22c4a9a2c7090aca1c3c2e185bf0b821c5c38a934502124d1a9a4c4dd100d4d1e9a08b5116ca121c9a08b5916a22da42038fcca68b1c242b285690e2a358e2718d62a323137c8c8851aa687138c403534185ae1d5a99fc0b505d63d3283ac4dd091e41d26a5c2d9025e352a99ec065073534b616c82b71a594cee26d8503216a2312939c88911aa49cc91951bba31246ec07e5339913e46ec36b5155858e17fc8aa921aa66f196c457888ca66b186c994528b8ee6))))) (q (q (q (ReplayFast.packedGroup 6 0x108234fc32d0d3e40541978ffd201200d41b5853f0a6e393c1bf883b20151a7e01a832f065a1a7c453900111cb0e4472648a78d3e0cb419780351ffe401c29b836b0a7e20ee39286730b991a7e01a832d06f2395c01a837706f20cb472980350d3e0de41b58537065a1c947b883e11ca91a7e1bc832d1ca1168601a832f065a1a7c2d087618bb639341ba8e4e8bb70e041b78e588b430dac29f8537065e0cb42d08e631c9e39ac72c83710bb516861b5853f0a6e0cbc3b0836d0706396c73085a11cb91d861b5853f0a6e0cbc1968e571ca239341bb85a11ca51a7e01a836b0a7e14dc197832d0ec21a7c44488370a160e141bc8391200e3ffc2d09000906f0e2480d469f806a0cb446a869f246617b41ec806512711d8601a806512811a7e01a836b0a7e14dc197832d08e2024480d90151ffa0dfc80485dba3ca168639285d28ab7428c8c4442ba62a2302210c8c50d0e462404e873f0a8a14dc19681a30c52230441f83dd14710c8e444850a8173136c1f4923280db260c3b080378a32143c28a8dd7212100d648280350936358a01ac037120a0b4c05c8491148e00d425c84ff254e24543ec8d8d11a227f40f3898c806b00dc01a85450a7e14dc01080190022152400e832311ba1ea42c2910d24220f1c4608d7300da01040f6894080db241401b80b9093e400c19188dd0f5244348c4809d092211dc1989091084201b2191c331065a48cc2f691c1118a1a1c05c8983064616848484323806e241405c849f2006124423b842b00db00d40088021003a006401b9211012220ac93789b7148e260c16985450a7e14dc2a483230ab61f5446f88831a1e01b46b98a5d122a033c80280b713fa1e0c79e455b806a0044010801d003200dc9088091115a20ac93789b713060b4c39f85450a7e14dc2a4858511820f1c6b9900513fa0bcc3b687710f0618cc52e86270caa352c2d68940864712fc52386bf0d3e0c8c4c6855b122a176c4db868f1191176e16985450a7e14dc2a4820700da23743d488c11ae60b64802824104f227f2036c5450a7e14dc2a488831ae64014036455b85a6136c6c689fd05da4ce436b89b7089f1f64223c2d50827081c13c87ec8647136c2a2853f0a6e152420988dd0f52230444f83228827151429f85370a92220c41a83239ae61b0c4db40b9864600dc169832f065a0ccc69187d91056111c25c8413148e11ac90186ed015e275405c891505d603f2223c32d06664652209c445065a241400c91e887df1a1c6d0432387de0c8a1f9c32f066648aa1f7c037120a124424d83ee864700dc169832d1ac6348c415832307df13c4523432389d202e427a89148173480c06489d507a601b608289fc806f260c26d830d00da00dc196927280db00d4036888901231f3446a8585078e48ca036c98309b60c3201bc98309b600dc797850909d2024201bc8e5006a260c48284db0e720c8c19688871112222c85f886b0f9a23543d291890b0a231491980370ab6157c2098d23106e20ec51d84770922229c3dd8689145e027c27580b900f601a403683ef07e6219c2ed844d0e05024619783330a16142423b84eb245628ba01ac03513062984482832f065a0ccc80a8ffd0122127c80483a50e1e404c2238a4709f611aa048c0351306241426d832d0122104e24f8d22806b260c26d844f006a16143e6809191120c3201ac983089e00d426d84ed0a12222444988d50f5648cc2f6832d07b240547dc831f061627ba01ac983089e01e476b803514d607cc4b740359306113c999898314c201cc03c8077065a405426d8887111223544629233106a1a241df85f5201e235491988c50ab21f348c48983089e241426d87390b920cbc1968ffd1b3e151429f8537064615242768867012200d40318f651f3a044402b858d232d00d6048810f006a1f8c3ca835508251726197832d0b91403e39f83210f253cc631c909a9e5f4ccc51d4ed785a6136c4038d0f0bfa12bc1f44a61865a40546cf9342889f113c3b0d2091209199e04e9188889f241424889831e621cfc197832d202a3ff476b83eb201e1d7c809832d0ec20cbc7fe8d9f148e2984010801906621afc363844f13aa3cbc17c8771019e108480886f52016041433387928ec30cbc1968ffd148e008400c87612026113c79784ff019d3cc619685192029260e48292af269648244c1849f269248244c184712006124441587d905a6136c2a2853f0a6e152424d8a471e6223743d488c1113e35cc4db81f113fa0f4c183931313aa0b841728915040e26340749084a00b12fc8024f3188e220ac3ec82d309b6151429f85370a92343c441883514ba35cc4db8f3101d204144fe900587a60c1c4ea82e50d862632798ca47004200641968915019e4c4c05b8f310f0627f2801c49b14c1260e1fd920909b6260c444934c9307482426d934d110e224c3ef87ab269e0cb446a92330bda0f649048491145e127c51d88c505a60cbc4c183e507c6400c80386670ebe400437a90049307272c486935103d6260a9a8c105227227ba9a7c8d5065a48cc2f683d914354abe482920909b60cb4957934b26924d3444488d5246617b41ec8a1b120a482423b92af26964d2426d934d110e222446a9233118a157c19687cd0b0a17b41ec855b093e28ec24884ed145e1a248c4809f11ca20dc01b886b06464d3c05cc0710bee) (ReplayFast.packedGroup 6 0x18be16d919888f70b3c43d4129865e0cb41d3806d0b4204a450f840308f618bc4f3809114561de46eb84e5212118be0948a1f00da16841998a250c5e22243e6883488f701b42d083330252289427d8765142a11ec822483580da1684094809120d628ac04e8a6a8c5f100c99944238c0227321b9c4e70c510cce199810506660dcc17f84ff00420064211869e86e70dcc4ed833311ae133c0108019086a4af43b9906d11121f34196883520d61acc589437386660bfc27f802100320dcc211c773257a040a1b9c33306e6235c17f84ff099e11dc9a3888901d218bc081871d0e52006401080d3099e0cc43e6842309c60244162883501ea2904103807904820b644b94a4d858e343a1b9c49306e5276e19982ff006a276c8ef87731499276e01a833313b646fc526c09114e1276e01a8a4d1406276c23e84eb0666235c267850714ef224c3d59062941f0b1c88947158806182a2a4c47d22250cce84e81e705e61dfc01a80210032477c0678a0f0a7e435c2a286490ed61dbc25c83330a9208442628545003a0c5c0f88b5d05790cce01a853700220cb4199828503ea07c489a813b143642a438a849f1c621c2c49a460b89aa0b1430549a389a6268a507c77f0a8a14fc36e916b04fe09cc0ec86488e2344943888d348e170cbc196870b23ca0dc44fec37f1c9d229e3928715234120ee3b9857e8e170cbc1968ffd025e40920f7c301021500d645380350ef60c0428089fd03de283c3858e5483df0cbc196812903de20ea507c8a70ef627f424f883b09aa11dc453877b006a0cb419984ed07fe141444487cd20d6027422084b90c5d27f60108011065a0ccc27286ab13f928261a783ec93eb11f405b8f4c938323744dbc859268d268e163860a92fb3e5c444493187f6142246bc0e92361229e01a83010a02042c07491b1099e229c27688d7122b122447fd1110a0d235e0488a76914f00d41808501021603a427291b0906b024483580a51381172617f91de806b07e401a88ff01d2367c8d840358d3e172401a87d78eea449a2e4c4d309a2283c45389ee806b00d448a8a090fae04a44f385c9052612247e647d7806a20d448a8e61134614dc00884770fae12e427d88d70b9224c409e8063024226dc4aa47d789da00d43a1897d0fae234248ac91513e920d67308035106927d6197832d025207bc4f3491581ee0cbc0108019093e124c4f380cf13ea0d3c05b8f32906b283c4d184ed065e40a448a8503208a222446a88351412124c24f89f5069e279a730c9a309da00d43bd87751412283c34784d3059a1d1446e88590a06245623b89149b3f139434f4d5d8a0a28d643091f68faf1f5c2824035946a07e41ff88a7006a283a493c091124d28d60fc8a3494cf02940714a3587f627ba4fed127015a110230ec2dd0c3a1d5a4dbc2dd1de5229e27388a6931b367c7dd8e4492d34c4c05b9218904f209c46f829d106525060c680891ab90f361fe83cc8b4325044fe82c50b420cc4196830b10561f3407984cf09b20f5c51a49418a9214dc29f854503f229740f3898d14ce26dc2d080210022192431c81f503e2250409e8969024202b477f4a678122299c72bc779224d39568d0810a8b4302742d04e51a0761c122d0c0a50b4226da6b1c2c71b1916866b185a093ab0b544ea4e3d89ce488a6d8c2db048109c610382f904e1367e71e837f07163eda6b1c32d06661ae427284409a4707fc363905c94d70cb419984e50875298680a83c71d4d275610382790481266616383d28c5f11dc26e84e509c6151429b80911482299c317862713aa142c44388930fbe1eac5308743133129860488a61141e0414468892694c30b1489c49d587f6299a317c091148218bc756832d20420f0c828462f81222904196862f078a0f1c80a462f8646133c4ea8091099e03d416281f1141d0c8e0488a410a8a14dc196862f12e601e44608e9b1d5a1f341e08322948f21842854a3b93aa03ca51cc4ed10cd28be2018a7093ab1f344449346824b049424d883a935742fc3e549838c0e27324b7c2f9227d25b60579068922b04a490489e6920b0b9c964406da41201b2453c331065a476a420c4e109f21ddc28d406d825213e4420851b0eee01b4515484189c220ee0488a2a906f0ff450847618ec228e4303896c8ec317f42ff895a8e0f13dc236469f8122283a2d0c09114cd158e27b851a88431c1c89243f3a5a223721d2d2f906fa0e4c1c4900086df13ec266433b86de0dec729412982520cea1b9c4fb07e50cee197832d0676394472d836d1cc50cee197832d06760de41c28ffe86770cbc196900906e6408a0f7c5c50749075e26f91f0812300d4048812583ae0cbc1988333024a00dc28c850f0a2a0db46e584cc824b0cbc1968563065e0cb49a1812483af0cbc198832d0666075c09285170a22158c26641d7865a146428785151b624242048c035012204a641b832f065a1d82048c03506d614fc29b832f0d3e02441c2836d070604a4730883b1cb904a634f803501220db41c2832f1cb5024634f85a1012204a2097c38b22f504a62d082d30a8a14fc29b8549269204a43ea88df1106343c6b981ef14b904a69a485a10a8a14fc29b8549118207b46b9409182d20cb428588890f9a235404891890b0a2314919802f0abe17b41ec833b1082075c094806324da26ac097895b03ee)) (q (ReplayFast.packedGroup 6 0x4c4c3ef8829133e28541e9899a87df0424083801f001e02b477983ef1df2282c47d91890f961f7c3be849d1f2e28547974ef98596041c77c892323121f343be8a1510560f4c47c4ef98efa0b9c0838017003e3dc424e8f9714a6033c05b93391df213642408a3d1d1a289a7cbc4dd0ac53dc61738a6a9ecb137424e851a87df3bcc4cf88f5137a13748c487cb0fbe4c4c4d683ef23dd3bce24e8ef29e7b13843f5861b23153cbe97889c29de71e24270800f003e146c26086ab229d3bae35591ee9db70b2c94a4ed789f64a42367c11d022e1b3a467c829094a233a756c4d32641361e6c3830a9d531b6436988ef265117ae3068ea90ede12e4261875b055a17aa754c2a905661d6c25e85ea9d3724742194e4d8dd229c22edc3fd1e350e96321877086770e9497d85db0676393274cd27f23113a5e6e180fc9d1b137419e90bd0936131c21d4e8b85ca4b22742c34f07e939e60ce91b2991f0b946478be49cc3103c2204e5588fa141a6f9c7610ed9107620e80c108dd374e37486e30a99323e0838c89020a31ac26a82c5191e374c07a4c8f820e32246e991f71852078c6478b929ba704146aa8c6a9a9311f43d74c8f80f231f40828c6b09c6041c644906b013a13b46a48c8f0d6647bc6428d9f88fa35ae88887ae9a93041463581071912135448a4d43858e459a699c5ed24ad349e3e688d52501330e04e919096bb20ac1854b13887a488421c4a7189f61da2535c2c109b64a52530d21901f9291e259845294831f3446a9189211e1d12517c77705b61d62515c4f909c21db43b0876e944b39e446844bf8eb212e425f876d213e1122016c02d070a01248d44a1f8486286e44e83dc8ec3165c3ad85e10ec1285636e80d4942302946aa80f0941f0f6409f806293df017499482ab055243fc3b5864111dd279e163920e93b713dc3f949cda33e1bc2008c0112515149e008852692e700446a4495b80224bca4acc0111be525560088d6a929300446e9469b80221a6a49cc011253924d60089228925700448744927802234ca357c0110d5d1476008851c923b0044693444980221122486c01120c923be00891ec8b7700442dd48e58022481246bc01123d522fe008904e88e7004423948818022453241bc0112285207600891188f1f00444404761802244022a6c0110a99008e00880228e4313ec36d87688e1b1c3477583e3205d1c361f083e51db51c2e13e90ec8d9f1acc11f469f89b645e2336c4d322f1182e2b2866d0c51014e02480528b430ccc3144545a54a20aa29fc415091e10e21e0c2f324710cce316856f07ad05e671f8e4506ee3902092c00d0e1901b61ff8403198500d601a806d1d460f0474b406d878a00de1e39008806b410475483c32031004603681070b42004401b8035224a0ccc46b406d8022042c0368179024914de2698a0e8a274494085440da22241b20bcc03702f227321eac4f90ed10dce17c876e802307c4008433189fe048a010c2ef00410cbe13c90ec865b122409441d7813a03ca091c7792211008613c91ac803b38bc0b581711f5d0066179876a802300440fc8331065a0f5c1b983d8802304242d081d707aa075c29f8537002207d40fc85d08023151429b801103f218aa008c12303ae411c1979027065a40341b8853700420064008801d03ce07d440e813b1a8624d2091c12303ae00dc2f685130c161c2c206460b8f1e19d2289c1f90ec1048e2f681d70a7e14dc0fc87610ba217340c1878b0246018a206c9591422180450f41d7865e0cb41d4832f065a075c1d34123865a414453081231d4d075e28985450a6e07e431581d7123a151429b862b0a7e4d04390840c8a2707e429f85370e4a10360fa85ce864739ac0b58fa683af04242d081f91435048e0d4895a81230ddc4724037812200dc19185a10cca075a01bc03701220c8c2d087810a6e0064008832d0cca19a40fb81f31146182c09d869f0a26048c1e283c11d323a2c0b68e848247004404881f30a6e07dc09d8019114619a4197832d12b6048c45f83a91421048e19180910c960cbc196812303521b3c0b68e8b081a3a32367c3230122192c197832d1d323a7c206c36d08191a7e19185a100da011c8ce451392722524303892a806f0c8c2d0803700d90f561fd83ff14210c8e01a80908253291c8fb409186620cb41ea809109ce0f5a048c1290b420c8c0488a2e87ab04a42d08a1b064504a69a28129093604a419183d5080204a4191883707ab126c50f853f0a6e0cbc196849d09ba173436792a88647144c50a89db02520c8c1ea860b89c22734157875a86470c8c50a89e713b604a423b85a10d3e255430588ee8d3f142c44987ab1112024434f87cd06620cb449390ad1219249e198832d215a27ba34fc69f124e25cc501c2e7243524763b090508647144c4ed812908ee041c2d088d709c6235c27283228a2728544f389db02521d9448e85130b420cce19984e50f25243628588890f9a230448649ef92aa23044f7491d91ae424402391f10ec21ddc2d0891d1406255430089ee923b2434305891d0c0223ba486c60b121928564ed83730a8a14dc89a862a86e7151429b83730c550f5627c85150a8a14dc3148331065a424402383d50ec31d8453889730c0229024f3c5450a7e079c32449db8a8a14fc0f18648939b1384954487ba66e142a41ad1e3230d) (q (ReplayFast.packedGroup 6 0xb9c97649ad82324aea4d3cd81110d26963bb8a2a92bf046c08e82f305791f9e08b895e8c9b19346a1403180621f9c897499b89b24c5a45dc5410a7222ea4cac2e712ef370c68a46e18236045c3704971858a17c24b6c3112106427a4a6c2911c61252e270861b1e7a0f64216875491eb0a4c14882db1a31211627c876e8f5f16ac7d343ef825a0fba370c625037d1b3e08c81171c2e3b240b58ec284db13d40448d8684bb13548364239858a1364079422f802e298a116c9f1264228120ebc7cd11123522066c017136626f40669111045a08e40eb8687045e40ea11cc00f003e02b20ebc22d09aa0b140eb823901e9075e11681d704731f2c3ef82391a9226b211ccef9082a124c8f786e111ea12e44b6846e83af08b4162822f03ae48ca117c8df1a9226b477c913483af13546a489ad25023be427188f503ae400a116c99b05c60b1481783d30f2e1a1c41588310bda1f3442c906b013a08b44d384e307ba0cf469389a5135a11e43d7422d858a0f4c41588d50856343c4a581f31371075e1e292d8819b005c4d984d5058a26ec066899b05c604362448fba819b04344dd801713660334162830109120a4c80d8fb7135a0b7c3d781df12ed04364dd80171366033417b8119023a09b406484891ad626b2066c017136626f44dd80cd1f3a1354162848922d1033626a82c52076237446f88590f564c841e989ad1336406c80788f4802f0434247810d019a005c11781d7023204745248239055208b211cc117047225342159119138e1fac4eb4239858a0b8c1e98cc3205d075e0eb910c845f075c0868539001e007c2a590a9002e0334422401783ae0334086811d022e23e48568017047a02741628119023a0c1c414882b0fbe1f3407984a51f6e248c88f88d11d2e277c8ad8994802f043406681d7215a046408e82a905b225c400b89df045b1bb41374017855e075c539810d11f2033427b82c50a82005c1e992c9105a28f43e184df082a133411c90db144e3e1c235848b015e1afc7d380e506fe3f0a0ebc10d019a0fbc36782a911c5033606681d70d7e293c08640cd821a14e4007801f0a9642a4083810d03ae1afc27b85410a72005c00f8415210a11bc05780cd04f609742e7822d05ce0b948a188f8845b09ec16281190236045c183882b105a1f343e1822d013a44ec8c480e11abe251a116c27b058a046408d811720ea1a1c117902f233e36944a341d7845a04340eb8a4f87de09f41f784f7002e137420a86b323de11bc7b890d483af043429c800f003e152c854810d03ae293c17282e705c208b427b876d0f0244fc7db9143923223c488c81e311d5428e3c091a0949f0b14183902f0d7b20ac34387cd201a46220ebc22d021a14e4007801f0a96075c47c86bd215123e617382e31246406c4ef46bd89ee0b14183882b0f9a105423780af0d7a09ec06489231d2e129452780f30e271a1c80646bd89ee10542378017003e041c06641d7858a0fbc13e89df05c60c1c1f7810d088a0b14414882b0fbe1f3435981d7214508b611687131f2e0432116c10d058a003c00f91430d7a0274056822d0dda3edc4ef88f9124602d48318e971056129493246bd8a72152c83a86bd045e0b143768fb713be23e449180b509ea3a5a8a1c10d0a72003c00f854b21520b1408e81170dda44fc7db88f9060e40bc41586870f9a199e3338244a27f08b41179074a21b0434856c539001e007c2a590a98d7a02b483a509183ee0a42527c2c5060e40bc4168a73128e1e9437f85ad14da1fac84882d92159257e26d82c50612330c8bc48e38efa477a422c2d91491043685490e9020e13e44af878120c20b140868a4f1b1a247a086c4db0e720b142a08119021a005c2a5811d022e49bc89f914311c623c4172902f060e4c5c3cb86870d1220a441587cd23120274017809f048a443415488eb0eda069c0d48071219e1bc40ab8f6d108a1e7c1248204a2870b146c6920f1b0626124afc95f227f136c162913511be1d147ce82e71b1a4a544d65135858a1eac3ea920f2312029447a495f9aaa462404e895f0d0e4b6c462495fa21a257c173891911d6446696d887e92bf136c1628307105623544af8d8d12324554475510d823a045c8be51098efa440627c90d6a1d31df427c8f64a1af137428d50ad8a8e14e408d8117037e07cc31350a994a60b146c690a3820e248a661c6871056330c1214a49823a045c11f91470479257e4af887f149142464b892c9147908e6007801f067a48ec58c823901591fae27c87eaa11f1bb4237508589ba123c27c90658f02146a830c4f923b126de2698999136e20c282ec83110b241b2827c2d9037d34961638d250e891fae3c087eaa077134c830502fa38e0c1a810c4830d8e1c027dbc0e91f6d25de44488930f9a1eac18382e523ee25da80dc2f7023204740648dd4a033139c99848f985ce0b8c47c501390521f7c9898a4f1f2f123c7cb501191a22652807c4ef0912134c283500d813a41d20ebc9df14a6447c83a84a503ad40162418968a00747dc4d34fff8e3246827ddc4ed22253ee6380903b06153ede17f909e9f5f20a490d4fa7860e40ec3814f9d923e1a3c47a4ef38a8e15043b68ef30ed13dc63be85c89e5f0b8c76d4ef98232047417b80c90dc209da779c2fd0c910fbe1f7810702121df4052899f11ea12747cb82c5135a) (ReplayFast.packedGroup 6 0x25e44a989c3031a022417691b711a10c6600781eb20210c5e505860713d50c5653189650c0e28c200cc00f003238bc3348f048033045c00c831507ca3b1218ac11900320f9470c816b1d95006608c811707dd003e2a385410a72046408b800f03ce07c4324801906320c5c18a8e2f0c523dfc32783ef8646018a18bc3190032151c2a0800f03ce19240fa892d0c7237ec18b43198642003a00cc00f03ea250c00c86770631006600781f51286079c2a385410c923c0400c4319801e0c644af41c78232045c03183ef035239fc75281c71d1d0fbe8268fa5038e3b9218ac00f05ae25b2007c3150a72003c2a585410a8e16dc52e83ef13fe0b1436781e51286173c3bb8f048d9f14e4007854b0a82151c2db8a5d13fe263c172830910521f7c4688107123116de18a800f13fe13b416284d50d9e263c17291150b6e0fec3708a368d9f003c18a89ff0a8214e408c811703ca078c4a186cf13ae16dc17389191f6e46fc16d85cf117516de26a82c509da16da367c4d5058a13b417185b78be21c7c88a9113013a28dc1ff847724e2287218ac00f0b6e296418a8943209e1b3c53689ff09a613b4163871b061620ac41887cd10b203cc4988509013a28dc1ff8d0d14391b3e00789ff0a8e150429c854b0d9e005c52e46cf801e27fc2a083150a72250c78285cf0e56174453682c709da134c88a83fb0d9e28da395c2e105c63a544eb46cf89a60b1c8bc85f10d0e18ee04e8d0c8b6f003c00b89fe862b0c5400789ff03ca263c17285470a8219240f68a6d1f6e041c8c087e705bd0c5600781e5131e29b44ff8919023b360c88d411b84c60a2a007c00f023623ec7db810713f2135483688890f9a23548fb899f05b63e2a08dc00f0a8214e408c811b022e03dc08e81e503c60bf4497895303ba18cc31d86770ebe427c15f86cf0b9e253471889ad062a0a4c2db82db20ea1e4a367c7730efa282c11789f88c77003c08e81e5125e0bf42a085390232045c7828f0118ea173c779872b23be13e47c188f4845f17fc7d5411d801e151c2a0864912f202242e1863912a607b4367892e801f08bc00780170c760b9c3a88a63023a0b1c4c4830920de3ed23a8c7150c77248c48882c709a63d4486e425da23e41bc831422f801e08bc085411d89ea0b9c2a385410a7204642a5811d03c60bf46b982c31b1a3a5c52180af016a37544e8422f8a8e150429c83ef0eee08bc32481e50b9e0b1478288e71b1a3e5c49d422f87de359c185882d0f4a13843bb87590d0e13e477986bf108211dc3809013123d003e00f8107001d033626a92a0803f1354206400f9f6e033416d800f003e02b417f811b023a03a494f82bf0a8e150429c854b022e35cc4d98a11014a0c2c4188859045e079449e81211c3a3bec3b98292845f3edc2a38541022e192412e91250c721d4478c81a91dfd033617f80e90a8e150429c854b0c7608bc0668107223235ca066c5410a72152c08e8973256a033231dcfb7057e443427684030c76135488a463b91f2294c888863aa21b134c2064f5185ce3d4449181e309da100c2e088eaa1f7135416290dda0ba0c22827c5410a72173c3c98f049f6b2344488425d84ba26227d5c40309a641ca7c5ca0b0236045c919887f0bda413c4a94e9591421b7487b89ac932b0b044ca44c5856a13143b7431786220c5c84f4d9b80f2366c460496b9d2a3f641e28ff4806301a42ae8030906b01a4018438ba30e20d4825838b1cd51c7e964896a8e37046408b871f0e3638c24a6c1690a8214e408c81170b9e253245dc2931c6119de0b48119022e19dc45d8da49f074c7c4fc4c759f3631d47af4f058232045c00e4f018a8205a429c81170232007401c85ce9c3b046408b8e1d1e0a05ac7804f7f8232045c7d98f8902d639ea7a8c2e505ce23c2737d251052123d608c81171f563dfc0b58e6e8f0f07e40fb81190236045c339878711ea38c273ec4d71a8538be08c81171f6a3e2c0b58e7c803b00747178f5102de3e0a484c909110623aa856c4dd0936146a854c68f22f1420e16c919ea0372154456865a908b0bf4422500384c643f27e1c82d08ee484a7ddc415091e11ba4b6c32112d900ee44e803b087d3e7622193109e7b139c3ae4959a0ae167c3b445638f22158a134c13512b10996134826505793be6046804d0f29083610691ce90df15dc43747318d661cc22dcc4e50d561e1c99486170c1a1d6439682ab0b7245442a647378e6200e439b4eeb89ca3b262b385650ea9174e27c84dd0ba6173c24d90649d8708cc88e40d3801a00240694ea98b1e15ac0c190fa9d0f0b4496d8746919f0b9c90d88cf22a9075e0eb91f69be70b148894dc389f61b6c3b982fd0ed927be3b98ea90d5627ba6ccc2c5105220ac3ef87cd20d2036c0794d878e960f626b5c2c11b1901b61fd806c870703a486e412f870604ba370c2dd0dc117ae3ba85ea8cc319849604d5f89ca3baa4edc48f13b5107627e841c874b0bf41d2432f85de0cba29fc4dd0a7d09c613e82709987139c9934a158efa285210ac2c9042929ce1699280829704440a54a4f85a63662524c29d24ed225e032889684330b2c10c4a3d85ba46ba28ec77b0a3928ae201850a944f13ec87e8e791ba5281627d8dd30ed927c627d89df85ae0bcc091c7791be6048a4e3c77300b926f63ba8e8693770bcc3bf91de9373)))) (q (q (ReplayFast.packedGroup 6 0x1f444bc43c9879223b416283cb0eee29bc083891b05ce36348178a4b241e1a1c41590750f9a027411c43cb89ba13e41e5851a91ef1e041238b25126d23b627c87810796435a458c4d91db51f46240848b14a10f2e4d288b1203e123c23b8785020e1f441e589a31205215e17282e711e51f464b0897911d90f2e26c8325065201e446087d110ae0fe41e548b1891e127427c8519134a1d0c23b89ad12f225b426e89a50a3213e41de8785064a0c9c47b80e9224a26bc31f9007083e40a426683bb00163a8445883c5207923de27c8519134a1d0c3c288f305ca266c3cb83c511ed26be1b090a291ef0b141de8325124223cc93782e51d161e5c8178fd9202a23dc47685ed0d0e34b443e842f22f926b64c38e8b03e62582115c8f9045526961e48477091e253e525810712f2246a49bc64107a924be1958329125d0fa6192832907d10f261e480f7077a24dc4a789a388ee1e144bc848f1425267e4d7922314a1253e1e480f7077a24dc203851909ea253a4bcc4f312464414989494f87920b1426c82e706560ca46ec897887930f243c2840710b7041c48143c9858a136419283291252216c15482e105fe249427087770eb60f24184485b92521364192832912da1d444cf82dd129e216c1e58079020e23b24a7c2c50f561f5446083d3129d24a619283291251267e18c810711da26466aa88c092db041c492493d811224f249bc96d108224da1e4c82b0bda0f224c7c2b5055e1d4249bc4f509f20b146c68a55082a24da4c4d03f204602c4804498585fa1d424b6c78512da260626d8739058e0b9c195832909ea25e64118831061125b619283291206242c203892892cb0b1c1fe896c8f0b25943c28107093621044928325065223c448585fd07fa02e24b6c6391131259608384f90f0a246c4afc78121590fa616384d707d1256e96d909892a70cf46c39230929b032437692b092970a5c3d14949840e43321f4c5fd07d2343a478c33d11e21a1c58c912290db23e44368452928f041c47e49458d0e1d1c2f68d688f0b1e144a1c49b108124f6193832909ea438407f43c990aa0f2249cc4f90a3524d61958329096e1f8407e478589f242b449a87850efa283453a893b1272295249dc4f32626120c3ed90b3124524e620a89350f0a283427c849b058a13d449bd20f10521f7c1738e97223e02bc84789e08d7b0b9c81786bd13cd24d639c832b0652136c169893509ea24b249ac4db0efa1e1439c8a07126a0cac19484f3090620844368922926b13743c2878114020b4c26d873906560ca44f984f510ce1f2c46991891a1e02746cb89ec926724ac500492f89ae17f47c0492d90ce20a4907492b8bfa48ca494c5fd0171249e27c877d0a3502f636382eb017a1c8a491c32b064e02dc229491f8fb2234248ec4fd1f0d246616d86ad1ef1244617e82ab055a09dc3af81dc921b1a1c382490989124c222b1c4970ac524061038db091f7227c8a2907a91f30ca4195882091eb0b4c06b48f189c6368404e8f6691df184408b412385e60b5c273812291d7390c0b58f5691cf1df41ea48e585123d7a46bc5fd1cf922fe2c8870f0b9916e62b685e3022d003e00785b89177003c4f74123801e048a432c00f13bd207600789f08fcf003c5024791801e289a3c7c00f1d351e1e0078dd28ec3003c3b04751801e2692008c00f0021149e00785268e57003c4ad471f801e4c12340c00f0d011c6e00789488d37003c34d46e1801e2192367c00f12711abe00789348cef003c49545f1801e249a2ddc00f0d5d1476007851c8b6f003c48e454d801e3d12224c00f0891152e007890c8a8f003c4774541801e16ea29cc00f11c911ce00788d68633003c45f4317801e11ca18ac00f103908b6007878e822f003c2a64023801e008a01fc03f1d8500662ab8834802f1b6c69a400f822e17b400781f703d6006449681f3125207e4497822d127a005c30d8d9b126d08b62f6800f03ee07e400c892f03d624b417281f312520b0c2768ad3128e186c49b83fb09a2445208bc00f03ee006408b893d09da07e449781eb125a0b940f989290586135411689470856445488985f1126e0ffc23b809d24e224ca116c00f03ee00640fc892f03e624a416181eb125a0b9408b893d09da135408c9329128904662449112822f003c0fb81f9003224bc0f5892d05ca07cc49480170f1a252c96489368033003c00c86710cde3c1200cc019001e046408b822d0ce63eca0e3c67324d5045e00c800f038e19a418a811702d638541f28e76822f045c76083e51f090c5608c81171f4a018c0b58e66845b00640e3c119022e38b40e38fad02d639c20e3c17102da38e200cc019038e003c0fc878d0f0e042a0e3c00f003217b40f981c7045a14446f08315062e0c2c41487df0632268c1fd800f03d604744c04317801e07e40f9831712a5071e08b800f003219cc08c8e310cd617b40fc81f303ee07ac29c8e6f124623c447581c711f6003c0f9830b1056235448487811b1224441ff89008a73003c3bd8018845b0064116800f0f2203dc1f7c1f9021508b600780190ce6045c08c822d061620a43ef831910622164718866b03f207dc3c083ef1ff20a421f7c00f03d623444c889851d5a2622116c00f0cd607e40f5897914160fbc46882f90fbe1dc444387810dda27e4269822c87df003c0fc81f303d6) (ReplayFast.packedGroup 6 0xf240008a65098a1de44fd82c507d214b41e785eb08361a1410789d30a9a0f4a1e7c3c90a5a1314319800114ca1dd452d925507920c9419485ed0c42187c4b38a3309b201e41fe901b079d17ae1e4852d098a18cc0008a650ef227ec16285f11316153489c457d883635da2a6c82f115e0f240008a65098a1dd452d877314be13943ae85ed0792196c32b85ab143248c41fe8a328a5b18cc1e4800114ca13143bc89fb0eea296c193832905ba259c296891305ce280c9648829146642fc9188a1909ea10041f6452d8792000453282db136a13143a9877913f6105421a80af0192274c58982e3264a02947e1452b898a0f240008a650ef227ec16284fb0bc219144c5913910521f7c468891301d214b492a87530a5514b61e4800114ca13143bc89fb0c8a262c162913910521f7c468891301d213ec3a6852b882a47e2262c3c907d213ec3b682f313f6468448982fd04da262a261c76f098a0aa42a684cd0bc61d6a1f4c3c90dda274c35f84c3015e0fa44da800114ca13ec49189fb212e205c416906287d3130c231846709f60f240008a6509ca495c90083e90f0e244c2f180e90999149631f85ea89870f2421a891307d30f2427d86ed13a60004532892313f60b14115d20f10521f7c6c8400187921cfc11589fb098603a427f82ff00021bcc1f48a4524de26d47f188130a4a296c3c991190eda1dbc45089670d7e1ba44e9851f05c607f490e82508a4b130c2928529a34219ac69a4525879207ac4c5822b13f6130c1f48a4500020b4c292830710561f348c4809d0f2e17b4817868724de26d47f188130dda274c21a86bf082a0f24057846304a644ac0a18a33127e10ac6a589668a4b0f241f48a45098613fc11589fb05ca0b8c4c589d3074b1bb41d243e98002130c278921d10d900061e484c305fe13fc52f80010ef61db48ef86bf0af900061e48a5f130218cc2618a5b10d213c4522800113a6032476b4001879208ac4fd8a5b09b61cfc296852b00021494290852905c60fa476d91551a4a001498b4869879208ac4fd84db0e720cac193832910d224bc7c087a7146617b41f6840107b20cf450c49818792130c69a86bf0db615f622d8a4489870f2448983c9045626044fd422b89b61cfc39c83c906560ca41158a5f13761dfc52289f1122613cc43388210f961f6468a88d113a6262c94186dd22d645b40f0857d0986259c4608a3307ae454c1ed49f98c720bb48e449f1879208ac52f89bb148a1dfc8d086bf08b713c490e845a8457136c39c83c906560ca44f88a45090627e44e984f110ce21b411587cb015e1afc010889f136927e61e4873909b627c452284830d8e13c4115486d89b60ca4195873910ce234c169845b10da1bdc3a2445b89b61ce419583270652116a4f8c3c909b61ce4195832913f2234c4f8886693f30f2427d89ff0fc227e452d887f03e2259a4ffc73909b60ca419584b7079227c24fcc3c90f061d0c082898b11a2244a4f8c10509ea244a1f4c3c914b627ec53283fd07d1269627e89a493df06640cb83629187230c718485d880621724f5c4e50d56488c58949df8f0e1f9c53882fd13af1664324499791f222223b0c75f0ec124a6201885d125218cc0aa899693a30cf458c83d6938b122453a49c388fa29424c3c5ff1d0d243e23e890e904f0b1c269882720752176836885d130d26ce4dd892092f312444bc8a18935f190472649ad89f60bfc4d2c54b020524f6276893c93470e943c9485794aa26ec50643f78db613ec1e48a65064e0ca43bd87430e4246844cb88570c662494276808907ee437c07f498988120fa24c3c327065213b41f6497b8db613ec1d2877b234223ca4b6c32b065213bc86c49618c821c82427c50b109e222a49ec32b0652141c49e88870536219a4a3c32506560ca46d990d8927b0cac194911305424362491c4e510c921c627f8122909b487422947858286094a1e4c3c90212251c42683c9021227cc279878513ca1204491887110ea21443f086d7223e0bb44e2897b142a41845038979140108ae19583270455213624783c90212258408388fd125225ec830884d140124a6176893c909b04241e48841141a21344f68961125121361e481090fd6280426f878513ca21044938a0d140e1c4c245884d12f1258608483c90f0a27944b089ed0fd61004500496182120f243c283f913c9253e1da811691db462426d8f7690db0cac193886c8b9b38ec2e648338cba197c31985ed1ace440a1e5c777224d0f261e58785079220cc083890305ce24ec1628307142620ac38988411451216e6fb83ec8e2723543e691890e262312419c3cb07921e142478a131276216a1e4c10711da20cc1e4890b0f0a0c94195832706520b143c087eb20c2421442b890f11ee0c1c27890071b9a20a421688672032136c49248ed90660f2c3798325064e246c2d5840111da262424583ca91db146447648538c661ddc4b648338796122c1e58961130e253c16282e712f220cc429498792c20b1427a82e707960c1c74b882f015e02d4428897913b21bb449b4979864a0c9c2d5840107292586162906112f242144b0497992760f2a4b6c6bf07a925861739161130d24de27b8fba91db0c941939029202a02c482543cba1d20f2c08388411242260453a43cba1d21e1451181070a3224847cb83ca8fa31ae442443cb94a2)) (q (ReplayFast.packedGroup 6 0xfdc000800309da0a6c1e48a0708ee0afc26a832b06521afc37689dd05c60a84831891d105202bc4098867054a0942150c29b057e11a421a429b87ee00044e1800387ee0f24001845b140d000e00183c90002135419583290f92436439c82a10536444c506400388b6000427682bf0792000426a832b064e0ca486c84b7000628043ba91a10c1a3732001c00109aa0cac19490d90536141c44487cd01ea221c43583c9064e1d344f28003128e37a41ce8dcc80070f243a689e5064a000c2908327074236ec6ce83a31b7e345c6db86f50b5a34146e4875f1b890e861e4874d13ca192c1fb83250742368c0588dd11bba194437a8de30ebe379a1d0c3c900020c941958327073a0e846d386f508a236bc22f89f2896f12dc1e48325064e37946fe8dc71b5a1dd41ce8a010e9a279225bc3c900021f2422d86b9108e268222dc00109aa24f21fbc2bf00021354192832b064e0ca43ad852b0e720fdc3bd851d2342172435f860d0f92401c86c845b0686121c50943f78eb614ac1fb82bf0792000438a8d350e221b6c36e84b71046213c42684eb13e51c563ad852b07ee0afc00084d50c661c5476b80c910ba213e1e48a0113322762426c001133226244e447158eb614ac39c871490471d6c29582d30e72000426a832b06524364433847708fa234c25b8a4b1a1e28b238ac00109aa0cac19487c921b211f438a8a4a8f9313b4000475b857e0c941938773250a22ec2728011224a468451e85e10c5615bc30690068a570fdc15f83c9141a418c4f086dd1a6a14ac87b877b14dd14ae319800109aa217225bc00109da0b4c39c800109aa0cac19488670a56234c04e88c50e8e1a1c2f6907e87ef20ac3e680010eb641ac04e883110b21bcc26a8d49113e12dc3e48d5f07ed1f2652a84e5133d12de00084d510520cac19484b68eb720c442c882b11aa1f3415f83c9000235244f98ed70b92105424989eb0ef628344998a7309c627b225bc73914710fde83683f6857f0afc000875b121e1d6c15f8001096e122449044b7896e0afc27d83c911fa0b1436d87c9123644e44bd47c9857e000426a885d0c6618e487e88f2896f0afc00084d506560ca441887ab10b213b48368931096e142448d890b0e720ffc492854112051d6e00084d5268e0afc1e4911111f91d360008325064e16ac205884f07291c5600084d509da265c83643c987920afc0008105121e12244d943c98002135419583290e2a0f2439c84ed21b11c5600084d506560ca438a87c9124613a486c471589ca0afc0008923103a13fc48743c9857e041449242bf8002135427782bf079225b428387390542221c4448f4d0fbe1f340578715141a02dc44f911f14aa26fc4f084798dda00821e4c2bf00020f2439c8479138a0afc52a800109aa215c49483f688f311f400043c9800211f4194832b0002135427784b70f5644dc15f83290656000426a84ef1046237423c83c90d0e231452a841511f2222423b885714ea1214514923b0eb511e600084ef09aa23e44448329065612dc3ea82bf013a14ac8358d490912215c53a43c9800213542778329065612dc3f082bf07920b1416582d3141a26fc4ea911f13c10f2623b843f06520cac00084d509de208c46e82bf079217b4919874d147e0cf48958a29082a11e452a474d8002135427788f90e990f2600084d509de0ca41958477261e23e4444882311ba0afc87883c924661d6e4988a3e8793000426a84ef06520cac25b87d501ea23e44448509078a0f244f6875b05d627244ea91f713511d6e00084d509de0ca419584b70faa03cc06d893487930ca4195800109aa13bc49642bf81ee0afc272881d07910abe27d841509ca1d543ad86b505520abc3f391f90edd1c5618080f707930f2408542bf90ca213400089c310ca11dc00084ef09aa0cac1948715096e1f5435584e5000213543b989c7250a0aa415f80f3013a10fc21e856f09821db43b785e108911c5600084d5054227d4956800113e622ec38a8a4a90cb213400084ef09aa141c44487cd09ca21948fb899e90cb000426a896d054227d2426c0f7000213541e4884d12da1f24085484d891200023e4c4e5064a1de42968db3085a37a23a9c6b324611d3644489308dbf139418a87548dab1acc4ea460d86d210d22f5d2230b6a0b6c35684bb0972185c30684bf08920ac434287690c82151a1fbc3f714dd003e00786170c1a1b7c36a81168a570cac19488ec879f3fdc8bf400187920004532852b14be22ec52d92ad13f6271c16e89670ee61aac2729223136a0f3c52285eb12260b9c4ca89d30b86262c2a692c9146517ae1e4800114ca14ac52f92ad13f6271c16e8967002246fc51989d305c64b22107c277041e17c22a6c4e50eb21d54155861f0c2216dc3c791510be114b616b87790eb114ae1e4800114ca13941e78a4506560c9c278852b13f621943bc84ff224e244c4da80b70906029422987c901c514ae1e483cf148a13c449d8483122614ac68988748a570cac193884c898b0b144bb43e985f21b943b843cf8792000453284fb07d213143bc89fb058a0f3c69a90fd1226262c20dcd8322710f3e1e4800114ca0f3c35a83cf083614ac1e4800114ca13143bc89fb058a1dcc52f877514b60fa427d85f1022e262c2cc9139105e214420a846b08ee25e220dc3c900021a8c53243cf8c66) (q (ReplayFast.packedGroup 6 0x258431f85c480e71614919807700e617d430188ec8c7b065c0cc83ba8b83227c55c400f801e4272282c2450bda342a1b8c8c1113e2dfa007c00f09da1354888850884d3468c5f0400f84d2003c96f84ed06e20a3c6548b9b0b822524652428f876613b427e86db002e18cc4988887217e0a3a1b8c269001e4b7c1b88ca90a0a11dc2768949194a41b444487cd11aa462444f88c5013a30bc343863c8a0b32a427692df0a0a35744448c2f0f9a462404e84930d6618f621f86b30926105427e80e905fe252436d801712f611ac47a87f10b320e7c2f6886d0e650dc696f837108ee0ecc27684fd0db6005c3198931110e42fc1f6834d0fe50dc696f84ed0a0a221c85f83b309fa1b6c00b8633051f0fb41a68415241909a600792df09da09a45f689e91952329c9378509091230bc4438889111a4cec3ff87cd11aa22bc343868d0d1216148c49233013a028c04f85ed23463194174828f1736063403885f7065b052c0e481cb010e18f4476428f83e6352c6528f31167909a6276800f04d22fdc16986b1100e07cc5f94269801e11141478269091232f44c18ba284d30ecc27692df0a0a221c44490bf0f9a23549739303118203d40798ba512a201dc039809f0e721d1c86c87450bea180c344881f10ca001c31e808704d10a3e00792df03e613b428087931262222446a89dd091232f44958cb8801f0a3c196800f09da135465384891aba30bc32590c3224d0cb61478bed194a18e44a38ca709120cb46178d3310f50a3e4a3837117ea13b426884890a0a22243e688c116e235745e7897905b6222c3d2828f2342449435f86e90e0245fc949428f97ea13b426884890a0a22243e688c116e235745e7897917e62234457850124ae0a3c2f686130c4212443c38beb1a6a16ac4e2437193c20dc24f2c2db0d6e1d5a4f0c77505fe14943f3861723421ba436f49dda342277421a437185fe134427e80e909da24c444487cd06e232e442388c1186a2e8416d89e101921bb468c8207110206640ca49e1997222442768847186a134449888890f9a23045d084890a0210d44f09257051e07b40dd849116860a447b18e3086e313442768931111a22bc44488550f9a221c85f83b30a0218e41f689e525ce227c61b92570bda417c32a8371224e0a3c2488c9c93cb134427689310c72279426884ed126218e444688af11121f3442388c116fe27ae864925693cb122444688af108e07b443d865d0bda16b492b8b2a801f124c007932893c346844eec4632089276616191388d632dc45f684ed11290ee635086b1022d067e1dc819e88cb13f41ac846508d2133469a85e70c91274e92185ce939b4c0c07a49c9892246124e2c6330ca90d5e1ab844093870d041d449bf890e1224600426989da3c6a037c06f04d206fa4dacd1f23b91d3e2448cee86c71d3c309836293671bb419745bd89f63fe21d5c491062a0d642de83aa841b030c10649a980c639040b58f9291d723ac7ca49a79fde392c0b78f9a9343018c7e7816d1f25267e9198b0a932f3c3c73180d91e6924ee25d893b1d5611aa4c5c06f004524960ff80a5043d0e1e1c983871c9d171634d85c48e87269c836443989f61d0a147c4150f261ae492b84e509f6184c3108439087a1e1c147846b0afa24924c4c16f05e1260635d892892f71054235805b2309171624986db0ef61cb42e2896692f313f417f87750eda44948d2863f0f0d1cae273872a92ef17c43c8496da462451c91e43a589f60e924b3c493082a13ec36d8ed70ef629c4846846a929b0d241ec49498ef617224a3c7730b9124b627792d68a7b14f449691768a7b14f42a19176832b1dc494f859b032a19224a2d1b5086924fe06580c3004524f613e8948927712ec88b4935856e3422440c20704ed1bbe3118615022d1b9e440802288971bbc373844a9267479409789fd1ff924be1488242925b08446ef4929868e2d5a440c8811ea924961ac8116849f050c12743c1a0ae167c1e0492186b60e9a48ec48915fd246e37a821e92270b7402e490f8d521122485c4492659240e31c915e91fb14d479148f98bda3442479c54f056e147a476c79f0a5d22562698509216a220a442c1b503720af243cc5fd0bfe2ec23f1c7950fc521b6696851e8003000477c414b8002052a1b2c00106c9001e00080068f2b00043ca452f800214ba434c00123a92196000887890bb000444a479f80021e7a3cdc0010f35215e17382e515591f263e48afe909f122c426c5ab0e05208e4688c108f932344609475b8942249a2e6c5650b9908be168822e8e9b0cf438ac4a3261d153e6a789cc8a5725143a24521840e1fb225bc5ad0cbd016692380228043008402c832e88b721fc83e921a87bf13d41ef445185ba1d421fbc6071b350f7e31c808911a2437c2ed43c9a172447a192c2db0bda1d2c19243a3880216bc83343a1852609ca1cec2e522290cae20185c080fb013403e808d8f9a2354046432985da100c044854e864f0b9c97a88d0811b000416984db231203d4687808d005e44b201dc13707be00ea192c245023e497215fc97d11090a962d68656854316ac20090668537204c3ff82e3028641da001c4e306923d9a000c0030002122414d83f70792281c0018477057e000426a832b065213b4150894d234234d44ee863320c621744148a6910ce1dd439c8a748543) (ReplayFast.packedGroup 6 0x2746578477066a47d2028c1e300a10d962688a251461015604492d480a3003c4f687d509a213ac23e8507111223543e689ed09fe041402891bf10061dec509405193da11f426884eb0a0e221c85f888911aa222c3e181050f4a1f3427f82f9049207cc5098a33186a267461b8409145a28d434387010e0a1afc36086c50b5616a469a86330766176c1f68051089a015486c80e501c60d940149216946b102416e84e50eba17b43678a111a6928ce26884eb08fa28d42834a1389a2227c50947d589fe13440828c3114621f5446f8a33237e200c658877b252e32b2519d2cb07f604a24f6c4d113da07c42e0c4eb08fa141c44587c311121f342e08447136602945e749ed93da134444487cd03e228c644f8c30945b222c3d2888d115e16b484d9165259d23fe275847d11fd28963e68a24855b0adc1568240945306341924a2796ea10ac60a4a198582048492e82a304352846319887a941b23045ba49b388fa4a32498c89f157d1e2e34390208a13122467d444785da27d2147c8a1074a1e4a0aac2e71a8d01b696f933f18c9003e0078a0d0f162844284828f1b86468c0f1806d21f60b8c640832b171d01b616284d5234609a449881550c8a191c35083b90be213b42498971222a0274223806c926331241348eda92130b1426a84ef05ce24c4889486190c241b23c5c509001e370c4d9828f1422003c0f1878a8a1b227c617450989aa0a3c4d98a0d1422468c2848a190a1a0b14185883110b241b467582690219143627e80e9194e122426a841509ca133428687cd11121714285450d89ca2e6c167889f01e630bc04e86b924ae289c2204509801e284414789b309aa078c3c5830b1062216427685090a1a141a3c5cca917360cac652462f8f1618ba47ad00f216a20fa3a7c89f15791c5e44f8c4a8a13142428584d30e9d108e30081b0851f0fec147430d8c0232ea147ca11141a134400791a3051e23d44a381e3058a108c1e9883110b20c32211c71709da22542118c908e2f2e5c5c984ed0e2d23d61478a0d143225f48d18909172a13b453b8924851f0a3c47a897d89da25f4492428f941a13441474a13986a24ac61c48f5941a003c21a80af020a284426888f514521224285888911161f3442a87c314320dc4071809d09ca495c35c8a13218928a608281e3174523d608284350a021e4c8d0846311ea122482248f5997223d465e4867881e219a513c56f0bc618aa512c88913d9288e171931683630b0c964829f0361287654f8607161528660f1800e942717b419a905e942307ac0074a0d93664272498c2c51262483a500ca8b02422a8215fcb0b057e2a8a4eec89f11822a42223c343087d0fce244842b088e2a7c20483f31255111e93782d30856122426884ef201e4cfc40388891712111c5c949d188560b4c4038bc69367079c007422f8c7208ba18ec1431f320c747d9492d85d2472a281c18d05da0ecc31c91c4890b121428141b1918201e40d844a9913e2e0a007ca0113ba003c2548c0909da100c4dd8c0b2666221c44487df11aa24b45f08105223e2aaa496c9bb1816302499186ed0b7a30348e8832b17a62dcc0f689b2895328044ee800f125a133c26989d1020a129426784a9080618e4512881d25c5274640e8cec925b003c4dd800f13ba28044968a0d020a277400789d115f128360828af5065607c454c492d85da022449691e70a1b12242864a0b913e2f4a503c783114128165858883153d23d62fe84ed11e928060fc800e93ff4cfc5f445578912121c576417b8aae0dfc0bd49fd8fe211aa4d9c2f304f226cc8d689fb8b3636524f9c5fd0c022a8a4f8c8c1153d27761fd800f13ba0c6c7ec49ed89da24924eec321001d274627d8922898b0bac262498b89c62742498c4d51b312496268893088c3118421a423785962492113c237044d243e3b9890e926b0b6449a432b89da0caa2aec3c50ab917ae3b985ea92c31dec4b0496785a6349a25fc773097d1c261738e968abb1574384493d85ca0b9c555460385ca0b9c55942af85ca0b9c558426985c6323a007c00f04d201b44b382af0c0609a400783ff17f20b942768501198a181466389ed0215181626989f2897b02248f344998eea149424c426984d2427208cc4d50231126616d86b108e612ec3ab86170a8e1e1c6bb426993e2180c157800f04d225242018ced09a6252460482e509321b6c20e82ff002e13f40748edb189224f420a8ed70d6625ec63e846b13320d64232882b22ee12f43e685e920d6027421f8345131509a64f88603055e003c2768269080618144ee426985ca0b8c134460589aa18124f9c2c70231181627682c5023233bc8d181f318fe2ed456993170c0a17dc03a807118161ce489c8829031a1ffc0ab82030402052c6c983e5039527c64a3860313db0abc007840309da27844eec50d181212244c1c2e50fe713546f942af855e003c2e287f3130601de3bd80770e41271605291ba93074b7c1fd8bed15b2329c4bcc2ed10cb022424491e68fe7003c2e28949001e171415792df07f62fb46548ca709da0b4c2448507110e22243ff87cd11aa03cc2c288c50e8e028c04f868d0d12468c0f98c6517360ba40c680710bee052c0e4c1cb07ca0722358c2db08e61d62301c3fb001d0abe84e82ff0c0614943ba87e70c2e0aba301c00f0b8b100c1fd8ca480ef)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x395c08547318c821e3a1b8c039001e13541b884a907e6221c44487df0f9a227c39844a999422424578437189aa00e4007837107e622243e6874f088e079c505437189aa244c62241e189aa003c01c81e109520fcc44987ab12fa26741b88807111223544b9911113bb329441f8b9a86e325f426a800f0072078425484eb24fa0dc4677891519510dc64ce897d09aa003c01c81e109520fcc44987ab1112221c43584eb12e60dc448a927d176a27640f58c0a86e325cc46a88c5246615643e685852312027c051927d08fa13ac01c89e9194e1a245cd80710bee274429484350d7e0dc24e8c35306aa23b24b9c207026a0b644b9499d89aa003c01c81e109520fcc44487cd113e224c3d5830b185d1c5e48a871692fb078484e494b95f24c4c6544731985e4c4c3a744a989aa1404650890915e212a462287311295254636e8d3512de166c10380e905f2147a4a5ccdf01d232846718987176204d43619083032e066416c899c8e6313b493e891519c112a6650890915e2338c76d91f724de0b943e68ce1180a22243d0889483c3041426a800f00721cc40f0820704f20b541f9888900721fb457c844703ce30320f0c4d5001e00e439883f3111223543e6874f088e282c0f4894b113e313441f81e10951252e26a889f18911cc626a8ce30e6224960828af08e6313bc4898c4505aa09e410387ed1112403c2838ce108ee1dfc36e8730922747dc3e681f9111222568368cde800b1b24365800490b7139435c8d74900f0c2c65447d586423cb2391c2eb0d8e1c8a39ed2c30e09148613e85208d83420422046a9a2d625bc4fd82708d07029493f461da24a18fc6f891a105fe03a433e86830c3a01ce15e8073034117061a7902c8b6b07fc028453d869e318a268c0bb016e2b22204c1211b810fee006853c87e713ac72a4371815e11620aec2dd02b90d9627285ed0e960dc482f435785c6252c1e9415d840e377c360403982ba00e215fc2d91a31093e44987ab11121f34162889f07a630aa11fc2e5264905762769111124901ce00d8434807300e4007815d049e0afc1b284d109d611f428388890f9a230403982db09a213ac23e850711161f0c44488550f9a221c43589c70d721394893925725ce1dd42f68ba1081208fc5c680bb1afa1b1c04e84550966103c1ab4371866a110211fd1270eea2e8492b86b905b613fc17f82071a3217943158571047e09ec5168b0e80e71344275847d0a0e22243e688c109a213ac23e8507111223543e6888710d642fc4a88ba50e7248cc8c4858508e20efc04f90d908224874039885b08b101ce1aa835300e50d964be8b9c857f4274127c10502ba00e41b28e5703f218b4268847d09d6141c44487cd057e1dfc0f3824f13e227cc2049050857f13ac1b882bf07e627421b8c1e7049f13444fa8295088e11f4275850711121f34127880711822df21b2c15d0072395c00784ed124a221c44487df0f9a0d9446881e7144d0d964608a9a849f1344275847d0a0e222446a8a05088e0fec60f889516f1057601c84d1001e0574082824f06c90576280815d0215093e275847d0a0e22243e6837082bb00e4007815d09a211f4275850711121f3446089dd113e111c0f38b6c82bb13442768925111205743e681e71419057644388890fbe1f340ae40b9826a1f52028c2e9049d00e602885c103e21344007909d05fe07cc39e84bf017213ac23e85071112222c46a87c3122602ec0f181ed1122284c07285b50d52468401c89a68d5317147e687250c273e4c0b78fce8b6b0bfc07482230b6a468401c801c8b6b1ca43938e28897f0b643b986ad0b6a1aa430984be94272d1c4958b42922731ac4958c6e8e7b07cc84e84ff05fe0b64268800f0a024b2c0f181ed11220a4451284eb0a0e221c445873d10261f0c3d280bb14621e4c4898b1f168a0ba48108a1301c5244e0f680e3013a27b44898e3094630bfc07482d92342449491f8d4d0b2e045c2a7867d036a35ea512ccad195e2cfc2048a2d2665284e3d1809d0d0e341a39ecc6b18da1cf459a49d3a24a24c691f8d1e817332b405c8cb0922738ec4e945c1801e07c40f184d106ca13ac23e850711121f3446a81f314261704362c773122517060f984d109d611f428388890f9a170427f82ff23ee30d461b8409089b28b40f68b2a82bb234449840518a020144103815d03ce0e0c085415d83e20144007844d05b21b140ae89b39a3204d40cb86ce8e7b102451646c1840e0be413d86c08d9f081c35c873d04890576362891903e6134423e84eb0a0e222c3e1888d115e0b6417c800f0d72495c31086130d9e42ac08b85c51366463487691ad02ba45624d9d2570bda1ae410382d904f627b4122809d13662b8456f84b714fd27b60dd92568d8b07cc268847d09d6141c44488d5040e0b6417c85010d8a03a468c81351bbe065c4cec2070e7a08f413e91810f2635024b9c8d50f9a42ba362c4d10d8a24ac5f9844715bd1f5616c8d19032e0be410380e91bbe1cf412286a70d7625cc2db86411a691cf6055873c826b0b6468c8197026a1cf635784348d8b2fdc2238ae2889b081c16c82f903e632b420480b9196224649658caf0a16427407484ff1bbe11345168b3f0d831cf423986eb02b243b2226c2f904f628b459f40b9881224ac16985fd11ba201c3d48859095e4624999850b0172) (ReplayFast.packedGroup 6 0x346c2a686df0d6a191c3c7485589fe184430f86170a4e46842f8874b215504ae92e86570b5204aa3d7c47f0f5d1d860e983e88d4b0f641ed8349076e008a2bec7610c22187c4bb87870d4a15f23b0c4e72616346c39586b70c8e1e42255c09d2189085635a8928834b202c3e680f301e2086c10f84ab0352069410a471b9986139c32286470ec217c438d8315082e45443b28f3d08820ae412a48058c2e1d523a4c4e70ec239e42db469d8b862c8a33bc2fd0ee64a1c3a4867705561a742f88e79022d1a763b9869d21fd1d2629d864712151c5e9638c268d9f322c68a8cf28cf7170c60746178c22187c2db45db959e2bec6be89c71609161e2e18bd68ae316ac200865e833715c40cd8bc10b0e46fc13492c88b0f2f044828b028ae3108c0cd84d90ee607bc8df894723422e445dc86bf05c602ec47d85708a8f424c99243658dae12620cdc19b06ca322417192c917810d962118547153a13641de82c503362e44831882b0f9a03cc04e82e31db62e1c92b8ff70bda449c41788af10aa13fc1fe83650b0e196c20b841516ee18cc37890fc8ae3449c5c3419b833626445e0419b85f2151c1de842317862a7407482c509b20ff42c38b77234610d45dc80af090604cc5c382db040e467c92b91b9033618ac2b886ce8b0f0b9431c91391db620bc5c388af13d5159e87c80e28abf0b146c645478602438a24ccd91190503e65bb8b91223e02d407c42738582084c18081d903ca0a4c13983cd815e13d438443318582360c49142998d2a2b020c8c5250eea1b7c18a86170ace151a0c7c775135e12620a3c5250eea0cc48b686eb0e2d051614d89b6820316b425b83e50cad024e1ef8bf0806718e41fe83b30bfa135c39c84f505da176c2c3885f10c60a640c7819110aa235441087e1100a0f3482f874902020734019855f0cf6024c0a2814711d926de4149138933b0be494d497d970e140c5eb497385f243b48d689fb0ee1252e2c08a9c925f16041ef8b76896331643108b3081f312c407c46218b5a1882492c2430e963f82491d20f060e0b9455745678b6e42aa08ace3b0ace173a089c113022a055a489cd3913b1241e3b7876d03a6165c68f86f108ba47e23a8c2db0ea122e627883b307f22822401c77b1005140e1fe84f50a0522561698a4090d316dc06a47f783ee22720d5c079035623023d9c2e503fe15162a289d88b0313643008079118216041e647b1840e09123d6c4d925f9188632b83c52135159e16e86210ace1d721c4d00b207e0e2473247a180c639a40b890488e9f0ebc2c983a68e631fdc11c46998efa4782341c6db11cd18760578936895347f43c24357816e04ca0aed1a10c3a1bc2099c683113d01b61b8800505b6271c099806d0052001439f8371042600e40ae431d894e1eb20aec0bb08fa13ac6a488871116224c409886b0f861e943d59063194e1b1c8108d7d08b24b3c22a825301ca028c025816f0aa60dfc20880670d3222e43d9413380da00a40ae803906ad01b60148371000a0b6c0ae8039001e31e426a8ca105c60b144e3810d19c1015e0dd81ed125d00a61b88e57000b0c7426a80570052057401c83f3110e224c3ef87ab00da12a400290631951001605d83f311261eac44488d50f9a221c40987ff0de60dc41098039133227a42c291892466231404e80a30ab204cc65289dd0bfe17bc0f181ed17da2cf4002878482671e643d0851d03e618cc5f68133173624b459e44a98072057402b831d06af13541f988930f560c2c632406d88fa01b42e2894b20d22664566431d89aa015c014815d0072003c6718c7919420b1c2548d2507a61a1c41588310f9a2164079809d063a11dc243843f197e0d0c28e8894863b26dc63c405780520dc40ae8039001e0bcc142877f020a07c406881f903ea079c88380570b8a3cb202bc62d19c631e45a98cdf180a21e418e402982ba00e4007874f0f6221a405d84d507e6224c3d5888b0f4a1f0c44488d5110e21ac409847d09d6038c07280290e6240841ab86c7195227a422c92cf04a648cc344868d00ad1cc63988ca690d300e40ae84d50e9e003c3d884eb18ca245463f47b198f23384650848905c613b43f9474f820a1354007803902ba1d3c1f9888b0f4a1f0c44488d50f9a221c435881308fa13ac2e28913267e241c57c8af705a646243a292330d8e028c344868d04a6116496780e500af163402b837f02de019c17887b10bde21a2489c4d5159a111c0f38be08e9f31e46708489267e24921b8c15d0072003c1b881050e9e11f427581d7184a1cc4617474f98f213546228f2f19411cc617187f28d631c8c253933e8b8b02ec05b8acc80db01b456c450d8d0e1ad435187010be237d2239c85907e50cc63ba85250d620786298873082bb00e400781e10e9e14342398d4911261eac18588890f9a1354489833105b63464103815d17360b3c079809d24ae1ae42f28f610c5505761988913194a46fc65384ff01d20be40ae8b3d0b8a28b2489c7750a4a44948d086410e2f1b942db854713c911ce19882db1a32062c1038ca1061620ac3e687fb24ae1ae4893906b013a0c94122813517610cc616d8d190ef20cc413c91a10bd21bac2db847313ca15c46bd450d83c21d3c27f8039001e248c8df84d5122613ac1f988890f9a1c5c2864913988a3384403c4ed108d1d3e0f0850106e2)) (q (ReplayFast.packedGroup 6 0xb0c1e98829105620b4409880b0f86083a0e7c2e30586242a0c0c0430336339409584e70302073c581427390be1534308861f0d4617c43c7418185ce010c0cd8ce5025619dc5e082c3060620a43ef86d719e215f42de86ed04e6315a095c043025632245e08c17031a0b94161819b19ca139c1938b0301d213fc4ec8829105620b440987fb12521f0c62b922324ae449c67e832519e243941db84350d26152a095c04302562c0c60b8bc1058646fc4ec899119fa27648d18cf1090620b43e1874918ad04ae0218bc1182e0b947d780431b02305a021c19b058a010c5d9812b030207bc5c882e30cee10d45e180af07a620a4415882d1026202c3e1820f170e0b6c2be92570d722ee4308862b0d8e1ebc5d5420f846e425c37b8a66830304ac0cd8043176626dc0c041cf886a031405f89ae8303010c0cd8bb302562a7427a82c50e1202bc6c68bb909f61bb420a8475041d04ae021812b17222ddc172819b17660b140c08303105220ac41787ff102621ac40588af00222f0c2b78b8724ae1ae42f6850d17222ee405d84650f46120c151863909e2073c32d83e308b115be17281ff046e1e8c3438bb90a1b48c41508baa88cb1afc36391a10ee62f0a0c0c04316ee0b1420d8a9c8257010c0cd8bb316ee0b9427382c502562e1c16d891917860c14414882f0fbe22bc46882a1153a2eac68c833d1aae0f5a095c2e5264a20a441687df0f86234454e91bf23462f0c3f78bb8808707bc021818101d20b140cd84ff086a02bc286812b061620a4415882f105a204c43587fb115e1f0c3d2856f0afa0b6c33b8435015e119467992570d721844315890319a6039403281e516c5119616d921f0afa139c23292570d7217b43088571199218ae66184e7086a02bc27f82fb01d20cf4315809d0e36110469a84c706d21a0471d83a88c57038c23b898a8adf15f416d867709ce13fc0748c8b1906120c27892570d72038c04e871b1a6a1afc22a840f04aa1102232d02107561192095c677086a02bc09582e319160c2c6b8856e825719dc21a80af09fe0bec0748303105220ac417882d10d61cac45787c30f4a15bc494812b189e43941da86c10c3e18ac3f346c1886a13fc07490e5076e25342a5462b8bda187c3a58791246218cc61f84010cb504ae24186c70f5e13c43818459187e16941a6812a8adf309c53384770916251c639450d858a31ec171892306060b6c414882b105a204c3fd87c309ca495c89386b9138e339c1d58cdd082a13342f1862b240215bc23b86c087570b8c3d182a30649010e28681ef05fe13fc0c080e907561e6c02147e385fe13fc074879ba1ca0edc34989a48d6f1ae49184043858a010c21a469389ce1ae405583490d25010e6a984e724460b6c181882f115e0bfc07480d30036010c60c863924ae17b4308865b0cae068420085a512aa334c02d812b867a0ea2021c01b01a602bc6a98303105a1f0c41788af10561fec41488130ffe0b6c10992570d7217b430881a1057a25540fe804300b604ac6078c83031a18e48af825102ae196c32b86f507c6371a095cd5309061e8c0718be3139e028c04f818d0c72457c080812b01021f8a232c68726150eae28681ef002214340c08d5303de0b14181882b0e561adc6a98303105a1e943e188290ffe139c17f84ff01d210d4057846517ae309c31c90e5125a0ed41db8b31134a0d241d580e3013a48f48628c3f0d0e3d3a1d5c41508ee122c58983ab187d11960578d53060620ac41687c301d2029453381a508ee122c0ff8c73067a11941d346b79aa60c0c41586b7190624a462746b79aa60c0c415872b243a1ada395cc8b1252316235bcd53060620a441687c30ffe120c4318a6701c6039402289b117ae309c051809f0c720204363879b125a1ebc8a4450d83de13fc0c08d5301d20b140cd8c7b180e063449189d905b620a4415882d10261fec3e1843509ca495c89389c71fee339c1928cdd082a13348bf85e31a6a18ac2319200864b35f43d1809d03fa0c920c0c1ef033614344db81808a4f139c985872b0d6e191c29349b7886a031405f84e7135f215435249038902240a0c0c1ef0336143416281810616264616d80e924ae0bdc2f686b9040e0c0441587fb240e25de13d81fa9207120c6694181a37e06041728c1917ae0c2c41691a30f86303c3f7c4830e9348745334181a34646fc181882d0f8620bc457882910d61ffc4158249030226c45eb8c59189e063424184f10c72240c04081cb010e10d405780e30146027c3cd879f0fde1d2422984b5082208143ce47498c720f8c84d8e26830346fc181882d0f8625dc6798435015e031453384770e9206024bbd21d14ce11dc240848319a6251e891833d13160ed43a783148a1b0b144a38c072346337407491bf086a339c0578483061620ac41684e50ff61f0c3d28a6701c61434623809d26160b6c103919f224e062c1924947a37e339c89c882b105a468c3fd87c319ba120c21a80af14ce038c623809d040e495c5149126925302940ff81a49247311c63d890b814a4c940ff890a92230484543490b834a20aa47dcaf30b86301a23ac4751392434a2c3c587158123b62008e848e930cf48f4420f85fa083c155891104ee185c42f420f85fa330c3a4820f21f9218e6a9921b10521ffc40989031832303c5f1928f17ad213623f884c90bf) (ReplayFast.packedGroup 6 0xbfc11b804301260cc4148889109ca1ae492b81150376015c04e8e3116822d54398830a866307fc021809305ba26ca11bc1ed008507fe02181f10215024e02181f10125070e00480ac8127010c0f18092831f309c4588c7a8127010c0f9818f1946024c5f88cb300860a640e140938126063c5f88ca318d2136465a8c33014a0b2c0ff82e901e61f2c3e78813101a13943d1823719561a1c20a810b086a02bc58984770265070e1ef8adc831f024c021818f03e6010c16e89c717ae309c2728043051a042c17f889109fe07b462c8c57166204540a191a6831f070c0498d530086438c0c782998ee60b7417f84ff2342243c0cc92888387070c0f980428387024c6a9815d21c6063c27282c1227220b43e1882901d20a340218891053210541b7863d014a03a417f8043253e07f451e84ff05820b742a386870eba0d8c21a800b015e18c40e14299858244e441687c31052354c44884ff05fe10d405780d30c6202940e1c04301c235147588f0303da070c08a81571e1205bc10d4093808607cc049418f91622bca0aec499180d024e04986c50085024e049815d196a30cc6518add031e468c655418f89b2120c90e813282bb063c049815d188e2bcc185882d0f86468c3f78cdc82bb05745eb84d925410576021815d18ae18e414c830b105e22bc0f684b081270cc40498cb286630b9c1988465093322c45eb433181ee311c1988c0688cb11941ef8c5688cb03dc1984299988e2f5c172899a831f339c62c8c1902bb0b9445841478eea051c0ae40438086449c14c415d85b644940c7864102b9010e3ba80428757186c3ba8525137a1b7c15486410ed6164433a4365827e0f6214cc04303f20eac021829911762e445c38bc3021627845dc82a781760d9214cc3ab00860a9c619810b01ee309c17182c3053211945eb85ed0c36366c49142a789320eac02181eb18d207fc0218bf1031a0ba4153812103ee2d0224cc10b0756010c0e786951aa64b2463d84758c3611963ba8525234244942cb86de8893034479643ab808606463ba852503c2064218ec9ab117101ce052831d01c5010e039804319660eac9568cfc875701cc0218cb30ef2449c03980431966079c60b877918ae0bcc5e08105014a2c0c4a082ed0c664b147688cf084372cc40ff8b36825709e410392f70b9e466c2c8832e81e311fc4004073808603c40398105173d01ce078810501e20bfc10d82db00e610d409586770afa487c10fc21f01a61ae4661820b1a6a0794148813b011635ec0ee420b8ebe082c2f8421f89fe0b6c68c819d10aa149a039c04301e20b3c10d8bf1031a11ec651821f0fc62fc463482e909ce488c65a82ff05b603a465584f124ae18441d581fd00e50eae36380bb09061e8c40a88190f3a21cc25a8454843f0bfc27f82db0ec2495c66186110c2e045c69a859b12ee43b210dc0f1020a010c619821b043e160465181e5168204848d58063080232643558325893e262a10fc21b008630cc0788bf1031a11ec651821f18d207fc1748811046e1a1c273873f218e468494387550c22112210fc0f1237e086e0218c33196a087c1498b41024216b40d78ca32356086a10fc1e5043e010c5f88325008603c4619828d234632d4655848309e2029421a80af01c604cc3df84a710d6114c1a6834f19320cf40c383a8843f079410f4365814a120c6be86c709e20c76099831d0f7d087e0218c3301e22fc419280a5031a32d4164836518d207fc1748811034a087c3e086871afa32ac9188c99091625121b2c0f10086468c5f88c33196a18e465584f109060bfc05284e7086a02bc06280bf0266038c35284a70f7e1f043e285ed0c2e1ffc435880b115e292422a891b0cad0c96021847b1945088664c840100c5086e75c80631eb20f941f185d51eba3d4c845839f07b106063fa817481e3010c07881811cae2e7a0c0c0f11cae0604078804315ba31a417580b504362fc42c08ca309ce19dc2be8cb509ea0d9465587db09061b1c96290b30e46027422c840f0d720d3c220833d1931086e021820f8b862b720c0c0f1040e042c13c81f510b504ae021812a81e3010c0c084e701e22e7c54e8b87024614b42748687041e2e44110911e841f029416584e70a5a1a1c3bc820f04e62dda107c8d1237a1f6415192a281e306042738043043603c46198ac1184e20742968587189e1c5c34386770fb631643d2902081e3139c08582d7103a14b434380f1159e029411b87c70bb503c6273852d0d0e1de48e685ed103a083c33b832501e2322c11086ce864b126464182218fb2202c11b420f83ea083a10dc1810086086c619877904e6161a10dc18109ce0b240858779239a14b40fa85ed0d0e086c54380a50242088440787fd035a06341398aae8437139c29686870ef247342f681f5103a079c107c0a5059219ec34e81210442202440787df0ffa1b5c14f81ac81e313d405282c9016e120c962813301c60a7425387bf0f821f143ef886b0f9a202c45789cb08aa114c078821b043e0f8c1f581a90dea19620c0c04303022e7c5d98a9d03ce24ba0cdc0b7090604ca0c0c18112962bca0c0c0430256079c49788fa8257160465140938126328a021c12b00862f04161819b19ca19dc67e8181191208ac5818435015e083c62b82db0afa487c6789063105220ac41688130ff61f0c1d59256841f))) (q (q (ReplayFast.packedGroup 6 0x46a09bca871682228408dcd6b16b503e65a082e504361512056c1eb005a07dc0f98043021e03e45cf8bf1196e2b74090818d0e720bb408d8365026e1dec3398293015904de01681f306ca043c56e81eb17e20224762411b859217b433286710c32183c3fc878f24f5043e0fb81f3086a14a42c381c701160d9400e8e310ef6046a07cc1f3005a03e41b28de1021e19ac09e83e905f205743b8410f805a03e4021813703e62f140908de103ee0d947af810f10060a4a09bc02d03e603e41b281370cd604f417c802d1bc21dc41f4815d8dd604fe1ec90f1068e253a09ec6730ef607ac0fb81f305160e1a09bc0f903d607cc09b813d16ee047454e413d85f200b40f9836502423d7c6f0876d0ede0984334801c826f03e402181f3171607ac0fb810f0242149420d8b76821f00b40fb81f306ca239207cc04303e62e2c0f5802d0bda199433886190c1e1e3c6a9830510561fec07c8bc50812306a07cc04303e62e2c0f5802d0c3219c4332860f0f1e354c18288290fbe17b445a810f026e03e2087c67103d6043a09cc5870a3a0d1c1ec410f9832043c5574137859a04840c689130359043e0f586651b6a2f8c0f586650e42265460740f981f22a72056c1f703d638c46f684b51c15025e1c0854a805b010c0878435026e04e404b81f503da0794159924d005a02b406480c50a1a010c92681950b960d9c2b781fe815b391c7e8850d114e172c7ee838f066100b60878137012e07d402181ed0566079409c8435005a22440ac816723421e4c69a889109fe0bfc07491770bd20b7c132402d808649340b48189027e391c7f38e931fa23e647de8555078600b204bc10f020a04e40878137086a13fc17f804302c6078c0e180971c76365409e8195015a0324062815d221615ac75485cf114e47a20aec2ff18ea1e4c387883904de0aac0df40ad8086043c09b8097032a10d40b1813d03c613fc17f8e3b1b2a070c09c80e9042246843c98725015a06e41fd81d0815b010c8d087930de62c544d488eb226609d4222841d1aa609640ae818f015a00f40a191411f1e3d1c032848d10ee22f213ac0d30c6209666a9815d031e050c8a080df1e0508460878139086a0bfc07482670ebe221463a4195a24a34d43878792827b0bfc07481bd036e159415e862704ce178469a40978086043c09b816303c6070c09c8435012e031409e8167114634d209ec10f086a04dc09c81630086078c0e18097018a032417f80e91c62442c44282671a6a3dec4c683a903fd025e0f1843505fe03a402188911c62221404b826704220c4c8d085350f2604f4399849301a5058e0878137027210d4021862d249a07ec0a8846504ea2c545b28b17168244645b0415183b2460a09cc10f026e10d417f80e9008604e40f181f103da46040e18293051243dc06480c504be09643948727110a38a47bd83ad03fe0194240837b07f2337209cc139021e04dc21a810502a207940c380432302058c8d087930e520a048d08793249a13fc17f80e903a613941d6859900b645dc86785e9083a084424c41638086493495b871906d2149a0a8c10f026e10d417f80e9008646040fd81d505120b7c2914139821e04dc21a82ff01d2010c159862d037a06dc0f882bd04b20a2209bc10f038e161c29481eb03ee07e40f98435032a022c021815102c6099c04582ff01d2010c7188139026e14cc00585918342126616f82bc82a315345b28b1716822c8c24c873905a20634172877b21ee1e6410d86330c1a3f447e383e302a1161e33286712249065608784350a5207dc0fc82630511058e5b28b170c0e2d52087c10b03e207d40b1819503f2079c13a8043249a18b40878f5a8a8f3d6c72381711fcd058e0ca8043021607e40f8924d0c5a07d40f38547021e3d6c09c81370a6200240b1854c832b0c6c085410f8a8e043c5888587024214945e28bb316ee06540194587988e25f45604547962e2d545438b230a062d820e1c54703850e1e7188e0b1bda12d4090819487030e041c3838887030e041c6838f1ca515c60c382928adf391c7e883791f8d15367f38e4702de3e621bdce651efa0dec72c454ba63a398a2a3cb6516aa17f45b04527875a139627281fe88cb49347238fd11d263f9c2328f99027e05bc7de83c316a91196718846516ca2c5c5aa8b6109ae261a292c911153911965cf8ca318662d0409084648a1b1e4c7fa420f973e2fc41078cb2819f016c06744e589ca0fe42008ce489cb399c8238393208112d608a806289332c5c24c8b548963381c1f18e2488cb1194031449996ca181c02b44659c5a0f147418e8902de37fa1b7cc5b17ae30cc08e8ac086c7226c031433199aa2eac61f8c7317fa326439c87b2856707b40fb862c83ff33545fe8cd11982259464c41c396ca2d045aa8b2305ca39f20caca9d01122dda08ac3e31ea5005600a81c280af2d945a08b3116462d8c17288b48087010c0f8805681273f7c78580df1c91015e02180570c4a495c02180570afe1dcc0f6810b0526010c02b857f0eea139c17f84ff0ee607b408a843505ba189442483d907b6442c1db81bf056e253419e842d0d5e152c6dc809316b63f6c2418b628127189416e81bf03320aec159857f0eea078c2738de1022a38c42cf819480af010c0f181ff020a024c893877300ad08de9228c9880af010c0f981ff09fe) (ReplayFast.packedGroup 6 0x11844d6800d001202ac1a486a50d9a186435385b90f0e38ec32085a2826301b427f82ff043609c44b7827d0dba267412c815922ee1acc098421b820a086c108889100da0dbc1c3847d06ca0a1c3598435049632ec6378ba509aa4c0c6a484030c720ba40c68887111221ec3ff87cd0bf617cc8af81cb01ea03cc0408075013e052c39d820302ad092e1c3847d09a60fcc981888711121f3446a91890c7621ac85f873909d602bc0e2824b10fe2e64201863907470d3c1ceca4707d9092e4358c6b1742326c174818d069e055c22c824b1f210e1e6568cb1045e2e721b7c22100d90d9608281fb042301b43bd8210866f1b1c3c2881b0e050cc605d86c708a90c4e47c92328593138c3a6844085830bfc07491252342347c2cb81990a9d098617486c701761e8c22a81fd081e356a12cc27d0dba25ca127c4ed07fe1212107c8d50f9a0b4c8c48747013a17b450f411985b21482086c10d02321354107840d17b1083e086811909aa083c12c8bda841f04e403641c3869226b2086c2c509aa043408c83710232070c1d5801118ba074626a82c503a1070e08c824f0582070c10784d504c1083e17284ed041e31420e1c2c509aa315462f84eb03850b06172813909da083c629424f85ca13fc08c80e9082a468c87283b5049e25b416089490db6005c24986490b3211aa160cc4309da121c3f9424f89aa3184127894920da317a08cc28102310ace1a79030855744948d0859703a645fc09f429d818a468469a86410cc604fc35390aa8503135412cc4ed12290466036811904b20a046cf8c12826304c42f48f550d5d0a06008828122220862144c47d05110a2e04e86870bda0f6c6c487148513121c5fd428188ee11f42438c1511e22fea04ccf75015202648954259823209648d184d5044230745f38a7720d9096608c91a3028e25246108be705c613b429b89bf12da1504610421989aa4d1a08cc219058a0462086c2e50219046627682e50231086603682190fa201b410c821b058a051c12c82e509aa437426a90a1259a33da12cc21909fe03a417284e70d72495c20a897104aa12aa10dc14705b61ab43b98757224a487c1e741478bd6051a10cc00504320b6410d82ff060203a428082590f2644948d0859711e609be89284ff05fe03a4132425984b20884269826104dd09d669e805084df0b944b8866d22360274343883110b235246868ccb09da121c29b4261a0ba446a12cc22105ca25c404e8259093e49c210cc0050436098410c4265a1ca0ed44da4261800a088413084ed09aa0b944c1847711e211f42438741199509861728971013a1acc686825989da0b9416283091062216426a91131a92121c667422181d213fc36d801721ca1d4c249897b0fe2464a108d1250c820bfc28e8d6d0421086e0f980050272086610c84ed0436260a10ec0bf1ee9086e26a847726364ba44ec88f1106211cc67d4219800611dc2768982800713fc07490e5076e26b405580028423186409f420f88fa1fca0cbc1971ea907fe24f852a83a313b40e1c403073906962768604831f0bfc25f41678d66489a0b1c4eb05c60b1c2698548818b1bac3728539027d015e1768ff2805b015c01680c5020a2b02062c043005a316c02b81f918ae079c5eb81f1170e02b643f88d30ffe27e2016c057020a015c0f881f5005a0314016805703ea079c0f8804318362ddc5918aaf043a02b2016c057020a00b208dd17f0a62429a062c043018a2f142e18b06818b031454e8525014a293a062c8d102361f62056c121183226ec60780431836136c99c829d24c100b602b81f903ce2c0c60b808900ae07c40fa81f9162200b418d91ab1d71015e02180c5196e00b4056805709b607b45a08c33086a02bc0528133066e11dc03288f11931015e0628057196630cc5cf804324be32da056c0c502c6078c5f88add008632dc0b385ed0159059e0b181ed005a0f6488580c503c62fc456e8c33008632dc02b8cb311a21f643e688d504320cf411040ad91a202b43ec4163818a30cc5cf80571966010c65b816303ca2d0410e8cb5024200b48d580630802057464c416380ae0314107415d893e04de19e8137224504f61da88cc818b010c0628c5b005a04f426d81e317ae0b940f68b3100ae315c88d8d43105e17b445783d9067a0e8c61f413d8086031462d805718ae44645c3407d85ce446c414882b0fbe03fc03e80fc81c30b9c22d40c580ae4ad4016810b027a0b0402181e3183644e441687c31052204c0f68b65086a02bc27f8043183602942da8a6709c60384646847700ca02fc062876119aa1a94377833d0e9d04f60858043256a00b45e2813d008607945b284350616029495081cf1056133c64687fb101602fc0628a190bda1a9209ec2c100864ad460d91391056042c02b802d05be10d417f804318360b945e280e90582138c05281cf034a32340fe80bf018a0af43528d570bca168209bc3b507b223344c5411b8f9a49b2087c5ed21e103e627a80fd01fe01fc026808c815b23549194057805a07dc02b8b31021e015c0f5804306dd015e0f581f7008602b45b28b4116460b9402b877b16c6136c8544057805a07dc0f980f90b0e0d941ec8529015a010c5b28b1703d604e402b8b6322ba1a3c7c681a91d5d03e60fb80ad168207ac591804316ca1ce40f98b17150e03e409b866b0b7a)) (q (ReplayFast.packedGroup 6 0x138c20a808909a60bb427780ff23ce1f6423b88948237135400784fb0246046c3a18bc88237003c27d812313760bb443285c31a05018600889bb0022043400181f9023601840f88a9e80c304e408d800f09f6138c10d896d0aae100c28588890f9a23548c488c5013a1a1c862806103e22a82030c3350806142c444888d10a2224c1798a2d03e2235446286890d0e1f348c4809d13aa48cc2fc85ef0b0a00bc04f82d30e720b544748a97152629e42d5839b072a0ba4141806106a21fb429781fd0f3e01ac412421b83e22a8a08dc139001e086c5848b0b12da2bac2448917031a068c26a84ed07fe093c99d888711121a3434487ff0f9a23548c49319133e027404f802f00e217dc08d8ad105d20cb210dc4d5001e0b3c0d1832b0c72100c8368b0d111222343e688d5115e03cc32e809d0b5648f40c741398272003a108c5ed049506ce350877b0db62584390863f0772045c2df872c831f2a5c43f8aee826313543a14033811200ca092cd81110e28aa086c125021a04c40fc8bd882630494086813117aa063c5ee84d307e6222446a883f042104c609889bb0249063e09292ad026304341b8812500062a942808bdb02624cbc5ee900f111200340868bdb00062a94092837102624cbc5ee848909a64cfc5038bcc826304345ed848906e20ef40018aa512ea2f640c78bd5016e04c45ee84d3201e23d40d988890f9a46242c2808500fe086a098c10d00062a940988bcd09120dc409284e70ef214b48e685ed0ada18442018a110f1d063e0868bd917b604940018aa5031e2f7447a821183e22db20c7c10d06e2049409cc4e710390496001810d154a24245e7410d8006043400881f90052051c4dd877f024a04e40f881f50d52063c23b81370511063e26984ef267e141c5b78be51156222209cc029028e04943bf89bb182a11f40fa84d50d5227fa092c9bb15622ad455684d307e6222446a883f031d043600881f9000600440868029024a26fc09c84e3103a25b4610412589aa2acc27782d5267e141c72b8be71112104c610410d8422395c09281f1201e222424484d3267e0b54209810c824b07c4092421b813e028c10cc795225104962448029042213bc72b84d50a0e222c3d288890f9a221c43587df267e2fa45be82cf263203cc03a8071013a027c4ea868704f2081c16a920b1cae264c60f82f30236305405b89cb010a1e7c10c91ad024a07d491b42198d7e16dc22c84550dfa17641a98411041b16a4297411b89c611e42de820d0196046a108cab11cae2ad4195818f83e22a3a098c0b709121ac2086cbe916de23d45f2401180064272002c4d31229000e0868011000600140828bce800b04c40828004826304145f981311c7a2fdc1958b7112a207b45ef8b1f0d66088410d8bef043202ec4458e990f8602740728d0d00ca2faa098c50102621e4c155413182621f445b8413189fe2fcc5fa848909aa03a428082cf0fc62fbc2759321110e2224446888b080621ac3e688af0f861e94079809d0d72495c09885ed17be12dc480827b163d051e273862e8273122423e8c128263138c1988d7d2042103c04e868700730024266400580722fb2001c105002204342808bcf028e2fdc27684d304222fd424480050a0e222400691a31122000a06bc4a30565004608284ff05fe04c40868139186a004426a80d7186e100c226906c81af063c00884d5186a0a6461c82d309da100c31c906d01ae221c444888d0bda42fc43587cd11aa214427180f30e8a29cc04e86871862086c68683dd185a0cd41a7839707da03645234011986a063c5bf8011186e122420184d52666092c44485ed0f9a4c640d48a0e80232dfc0c7822f002230e209cc10d0262063c0f98138831f00e46174139826204345bf818d09da13fc17f80e908ea30e48b7873909a604e461b848905be063c28391a321ca221c6118da923e5063e2808c31031e35220a7c14f039906863068f7b1a6904c60868130831f0034444413180da0414280813105b207cc0c781a105821f443c941a18fa21e4c137418f826207cc0368105031e25440f686b30442068410dc47708fa121c4c58c96834304141108219110e1ffc40981a1197631bc6588b470c720ba405d826083430414110821911161f0c4468851111223543e6888710d6204c85f87ff0d664624919809d0bda34341ee8335086a02bc0d08c6b18ce2cd4631853d080601941cb41a189da0ba40d084030c72086c130c14304e9086e59f83a3167506865a19301193505661518050827716bc32e413180da041427f82ff01d214040988159040e468c965821b0ec2087413082db0d72495c661919f0c2e184408b84351a6a06842cd80af0432002c876888b04f61f0c09d856684c3496c27181050f26449408dc11b0d49086e14e806c82b304c4036810509fe0bfc074850102b2138c10d879305b6495c3f185ed25960864443881310d609841258c6a84c313b4965824b19720984656424b880618e443d421b89fe0bfc0749125234209944984159912204c403681470c9604142808003259613549818219110e2224445881310d61f3400687c30f4a03d465e8c6f174a32c403a86c7204213b405d80f108b21c0c3c2825301ca16341aa855305e1003627187cd11aa4624462828b2465002626382c88007138c27f82ff01d2439400183b7076a) (q (ReplayFast.packedGroup 6 0x2c4c76b42cba0da32ea14cd1f70f9a22240eb84d500da03340148299002e41b46564299a3ee1f2c3ef8029044209bc56f401785fe13fc07486db002e0a3e8728493076a464c2cc917682473ea457140cd819a01b44038123005213548fb87cd11120eac8368cb8842b13fc074841521ca08541da83b70f0e070c69a91931632166418a412985ce0a62091c06d0052140414782cb0252048c12582d702b6491c21a846308ce03a427d90e503862c6416690d085af04a426991a31db60b9496942cd813a1a1c4134123851e0b2c09484d303ae3b6c1728c1309da07ac1108122825301b401481d7195e25b464e848707fe04a2165c28f09a612244e091d0851f00a428082cb100e13540eb8edb19f60b941718c21051e324a165c029100e32f2125d09d0053079c014422189aa21848fb412383ae211c67b411ba04235f41988687013a3982014c1f904420b5c3bc8029000604340368011024615fc88184fb0bda046c55f8c510b862e1208dc47d04960b2c08d8c508497092c56142cb88fa0492014c105005226ec26a81f903ae47dc3e587cd0fbe22241664029844200a40eb91f710e2048c3e584e909f61f7c42387c8844300441108003021a13540fc82cb13760f3c1f48c5106522afa1f4c1f9088e3524561888911aa20fc1f443cf958e111c62a42cb89aa07e416581f9079e0cac3a183e983e22a421e7cc5d12f22b0a165c4d518be1d0c5634221820a08844dd82cb23ee1f3444487cb0fbe134c0eb81f9059b41b44118afc84430b2c0eb802903f204148fb87cd1112029493782cd09a641b42698b0919ee0f3c24382208597075c0fc84d523ee1f3444482cb137641b467c42cb83f204148fb87cd1112029416584d520da13545858d03091208821e7c96d19ad0f0e17c8db50d5225bc6b6863f0b8e1cbc41b43b9879231ba1d1d03f00c605c473141aba592048414f81aa8737170c5bf4133817604ca1cbc60d23410c4e891833d093e0ed434d8b1884cf1a1c189844083d3075c1cb81e909a6003c13381eb021a111c1cd426783ae0e5c23e84eb03d2134c2838889110e1f7c007806d088a14040b19313156e099c00641e98702075c1cb800f158e003c26a8909088e30e40f4810c873707e455c439783ae0e1e0f58002870301b499784752139099e3bd8db510061b740f0863f1bc21a6c85585388037006c133859086e313fc892899d0f250dbe5588ab5149a2aaa1b2c75f08dd0cc6241833086a3138c35240f189e203c2196c2e503950b3e27888ec82570b5409541ab859e06aa01dc42900750c3623b838083c314ec0f042b7821a2f5a008c213002101be15b806e85bf12e449d42c982d2230a160c4c30ed10ace2f690f4855704847af422189de0884283429d8c0e0c3214cc2e515690a2e4338894851323446104275815e1c22138c967105509be4688bf284cb1d0c08641d183a20432130c2610b7634d2130c5bb0841093e03c8ea6846b2eec43c8bbe841f392c9318f5e82b713fc4d191a0801f003c280815a83ab41bc50141a1885a0f620adc10b0426079c0084059a46208d491e400f842600440f1800f042607ac008400f80da084c008800f020a1acc17d80e90a02016471e9181043e075489d843f261e454c87840598426004400781e5041e041435982fb00b2056c71e843502a2068439b824f25d634d487786470cc204fa127c6b30db21b4c3af813f03ba23846bd41a19c7a1acc23b81a1113a08be217824283431b3404e84d503410886932888880b301641a480ab0d99087e3948ffe82b7138c1a480ab01a6493c2204059840e08740ad8058841f124c030820e84370de48154211897643d2107c2fb248e2692105c4ff035b25bc0ec899c83434c0c51d400f842600440f5800f00d904e64d3910f18e9003e0d6800f088a084c00882fb01d2140489291a1086a0754323860d0a9e0b6c16c813925d2128c0d0418f859e13540794139831e04e209ec13d0d9906b603685010426004408281e50f26139c16d82fb086a054435c925719861f44105885503ba0a4415b8d74801f041400740a9892248f403080a90045003e109801103d6003a0c7c05b067a448c1ec90cf076a14c43144139867a448c1ec83b511fa18a429885650e3d003e0368139042600442808793001e10d48d08369031e08440d0ceed20620f8c822418f8426004428081390f26003c251833d03c610d48d08369224a0f64322864711fa198438f400f886a46848928645001e118c23389810f0d04e6036813905b6084c00882fb243e10d40f1821e828f016c0d04139842600442be800e80c31054929401180c2043408d80110006043403081f902721dfc0368147050a1acc26a81f107e607d4444815d041e2c2c577840b1fb104e608d81f9027201b422284d307e62224280800c8273395c0368b0d027207c413c8e5716160b54551818d09aa35241678889111a1f343fd88d5115e03cc04e90cb023e06b42f684030c7219742d58d89031d04e622280d115aa02ec098c31b0fa9046e26a844680c300440fc8003021a0044030811b00da04e410d8477026233e424388f11995086e26a8054842311dc97488f10a1104e60a384d505da04c485084bc823701b457e811b03e22a6a08dc11b045e2c0208dc2d5028e24743bc821122050186008806103f204340f8811b001e) (ReplayFast.packedGroup 6 0xc5c8434b80062f12198c00315390cae0018bb28653000c5cf431580062f02186c00317850b5e0018b5a859b000c59142cb80062c5a14cc003150d0a560018b408503000c5b2427180062d52132c00316c1092e0018b4a8493000c60342218006305a10bc00317e108560018ce483d3000c64441d1800633f20cfc003160d064e0018cd4831f000c66841638006285a091c0031981030e0018cd2817b000c61f409580062ff202cc003175500d60018c3518ae0b146c6920f18a220ac389877718bd00a60018cb7001600a42478cb08053000c65b816300b2327c1a78003016e00a465d84f3001632dc3c09061006a2fdc43a87e100ad00f6799932b1e6d00d60018477196e116435f849d197a1b1c06a8c6e8053002c05b844500b2327c1a78401006a0714123859900523cea01ac00300b2327c200800b006a32da005c059193e002c658834f031e2b8c04a8cbb080200f405b80b3a046071479a4095800632dc04a87eb195102560c78ae3001632c402c8c9f0166064a01ec059193e11dc240800b196100d628c90288053000c65b863917ee146405e40138dda00a2005c003196e002c26e841509ee016464f801307ae0f641da92010f0e11bc4ed912100d9004e0018cb71f2e002c26e8059193e32a40098563197a122c33880348027000c65d8ca9196e041c0918ae28017000c65b84dd00b2327c005848b124e32f2005c003082a32dc27b8059193e002c01e80130696030c0cf878708de276c04a90db06a2210c12a419f800632dc27b878712f5030e0018cb709ee150c29d83b5027e43946e784010c1e32ea009c003196e137402c8c9f0a6214cc1a3856919520fe46e78f7d099a004c86d400b800632dc83a819f014a30e42b980591f2e13dc64f80c31b9e3a8c21281d1195221f41a5807900162e941dd863d05b2178c0df41d18006016464f8cb71f2e41d40cf80a518721acc65e80c31b9e1a9c20a84f704aa04fc0e88cbb0b561ba481f859313b507460018781196d030e00180c3196d067e0018cb700b23e5c64f8f0f018710043c08cba817b000c65b8633108902a63748fb080b3000c65b80bd092a01640cf80a918de030c06586ed0b7a276c1ac81d119520d448bf81e3026d07460018cb7020e2b8c0cf8123197502a60018cb7017a12540838ae300b2067c65d8249015232a4091c58107be048c5d240a9867a48f449090d480b3000c65b80bd092a041c57184f7082a3e5c0cf8cbb1f0e27241ad86bf09ea1bb402a8c6f077202d488f8c390fb21f3402c863917ee078c5d288c11952491c05440599e763cac1fe8059195106967878ef701ba386a091c1e317ed02f60018cb70936000c65b8163000632dc26e875b197a069404e81d1000632c42418cb709ba03dc6378123017a1f6c20787a50f1610f20e8c003196e06940528c39013a32c426e875b197a120c05b84f9033e32ec17c81d11e5209ec5a385ad1e7e38ec2e9834324e907460018cb7034a029461c809d196213743ad8cbd090603dc0cf8cbb24e2074465441d7921a10f20e8c2f909ba1d6c27c81d10686075c1d68e3b0ba609ec1fe8fcc83af0be402d8f7b06d21dc20e8c43b074e106406741a5800632c465b84dd0eb632f424184f3016e069425384d919520cf407187bf10d6114c1a683a6834b000c65b84dd0eb632f424184f3016e298414a927f01e5067e0018cb709f2257a0c9c1eb17ed063e0018107196d058e0838ae2829f03440a18f25016a02ec56d40a789424422050c3df1519020e17e808e80d7136c1638739226e4c5c34f8797105220ac34586910bde17f43ff81130f9a462405080a7042e055c035807b0f721e540c9885d010618dc0a7412587fa197a08dc42b1d163082086d1650cad03366f0876c816713cc46883b3069e0fe404490e0812f1d7c0cf8786810b021437c8fea810b1a1c44786f91fd901b604b830d00da0e241c2901680db0e4497f405589f60d9200fc003194632641868034803717fc2fe8b9a801f0d3c7e54003801e000a002c77b0dba0f0a001c00300360e1c00181eb000607a400d810d00aa2afc00280771589001600d810d00aa0014563801f05ca069202ac909003d00a649f846e803f001400181e9003600a455c8c391862134c02a848900ee30da002c3810007003c00d80850006007c62f82c700da13b40028c5d09c60334614816301660f4a066c01f0036000c62f8085019a2b0c26991a311fe3142066c909010902ce1388c5080070214001801b00da19dc00f828118b9007e00f80858006006c0148c350166006c0148085157213fc0748c35000601b4923867703c6139c21a8c3716fe100c99988890f9a063c04e80cd1862439410a81c3076a118c86292590629033600d802900da100c33b8c372666222c3d287c3110e21ac27684e7136e308c363811b109a0cf461640b398720cac0f18b7e810b03dc12540118166021407d4003803603340088003024a074456141259212033600d810d000600a4066806d002230d455c81251872134c132412590760e6a066c01b021a000c0148011186a2ae461b84890249006e0eb81eb019a01b40eb93350ef6084c014824b01d20bfc3cc894924fa468421a863f03e6006a0ebc4d5254247dc3e68889014a075c26a806d019a084c01482990cee0b2c6d0868709c608846568493082a))))) (q (q (q (ReplayFast.packedGroup 6 0x2a7c09d8fe30a1e137c16387390f2e1a7c2f681a70d0e0f648788157093a126c217834709960ed40fe8aeb039a2a2471b85d500ca39d20e6c1e502fa0aa40bbc9070b6e023a09dcd550b09030658584db02ee04ec01a848309ba11140e68ad101a203041718d251d323cd498b87970d0e02741e285ed261e43c457a41cd961607345ae8b0b09b6235444a82b3133d08be26d82c503c60abc1838797105617b41088894839b081c57a842b153e0b645ae87cd11aa1fb411c88c525c235620bbc4dd09362104585873909b623c457a830b10561f3446a88950f5a267c20783bf09e220820b1c4db0e7220a4145882a827749bc585894315d649bc5858777014a13e41538ad101aa0dcc37286eb0c6604ec57a8617027d04ee18e8238826b010c232405d8f12017206bc13525ca0afa00bc4e1145d003e02180810c96003c92d810506e21fc400b80d72346100a06bc08108020d3c240902321ee1ca4392871d0dba0bfc27f802d0e1606b44b9893302ee08ba00bc79308c2228424580d70805003e082804308420204200864b0786003c3c98435015e418c414882f217e21ac457816308e618e409d865b050207b4246801708060d3c24084f10739058e02184210786418c41788af0fea020420081e30696079414085af00ca05d432f81a91c05003e8d086bf008610841e19063105220bc40988af001e0e0490e9096801f010c04084ff05fe1dbc8d085970c66100432e914b0b5e118414085c9050e091c007840282330e2492f8328811b0a1c39a4081820e020404a808d03c60162046c311008644640c94081820a010c0c984db023210ec17483b90102455402c40818772010c08c843b0086064c16982e9060a20a440987ff105618e40d1816303da092c0a181cd065a020404382a3011a014208cc193047e09ec18884db05ca446c8aa882b0232016213dc0bd020a0ee41728a6a847f064c061827b017a426446f87ab047e0c4213dc27b05ca0c4213dc20705ee064c074864b04f60c44169913908b620ac3f682d900b109ee0c982d309b6081c0e0827b04f20ee489c9179105607ec11186870f9a0b643334311820a0ee2100c043069506be2d68e5106150626270851a82c3079c0fa831106420c6c0f8847903f200b4021822102c2047c44e81af04920f640a692350ede178c25c83d682c3088423c804308e617fc16681890a8e2c542ca81610d5204aa0c4c0430c5a052c0c4922d0aca05748b84189841e0b320c2d0712465052e298922e8237387c79480df1de9012e022804b1dbd040e4f98a990bfe2be2063ca1d15e9030605b80bb15a1025e1dd842b0651014e41487ff065900de0218105003e1e4c8d080370522014c2348ed500eb3f2c1f18fd880a70bfc8eb403785fe475c021801f020a1e4c8d0844508d2118c0f28891006e1234316811b1fea40f482a8e7b1f66122c14680df080a3c7442582310f6e014c7c4403783ca010c00f81050f2646842318469224a165c17f81851a3e45fc2f483d91eaa26941a08095031e10ec1dc819300b20ba422d401f8a5207cc082894905fe13f408180c70182007c892846306d202bc01b81890dd21b8c35f809700ea14e41a8407580864c0c195844d087a0eec091844709b634948fd82e309161a2434693170f2e3a640f5807100ea17dc04f814a812f010c98186bf0676025c07b844d087a0eec41484db1a4a47ec1718813262e1e5c12881eb00e201d42fb84470d121a34100814b8296092204bc6e90dc614e419f8341012d0cee1a5896d06550626082894905fe13f408180c701820da4231801f224a00dc021807906960ca41b282e303121e5c1a283430bda025e04b80228313010c0828079061a01640fb8897059500de37486e30086062419d83a7008601e418684a1006e20aa03cc4d9085601e41e18a23084100de46a87cd2606230426c834b00b203d49198471091600da19dc32b01ee113421e83bb1056136c69287cd1a424c320c4c53907b103de226843d13320eea00fc1051292424431f87870c8622443af82ff09fa040c23183690d7e02bc0828043003e15a42bb82c9031207cc14a82810596121c26d93171a8606a47af401f8c8604140fb8587038e03dc1d3833b003e092c21d8095090e0b14254411b888e0ecc08d830c89430d2c194899906c912661f4840903d213141db407d89e601f21c3c8d1044103de33283d8806b0e1c01a8107158500d607b8499006903de24c8c3505ce03dc1c384a108ee129c62884f3016e1b5c3ed87c32166127424d8c5d188203942558c2901a20a343638f2706f21162255c38701aa1afc07844a79f2e0e1a250c38709ba24e41c3449982120e1a001c0031b0908de0018236805b000c01640438006010a24ac0031af11236001924c8913000c6fc44878006354a242c003218111f6001896288f3000c5bb447580062aba239c0031835119e0018a5688cb000c67f446180063402226c00319d1111e0018ce6887b000c63d443b800631ca214c00318d110860018c8c883b000c5dc441380063322206c00319b9102e0018caa8813000c6784403800633d21ffc00315d10fee0018af287e7000c56e43e980062c0a1e7c00313ed0f0e0018cb68777000c65143b9800632621dbc00319650ece0018cb48737000c5c34389800630ca1c3c00318ad0e060018c5a86cb) (ReplayFast.packedGroup 6 0x137c1de810703c607c402d8de107b20f6c4a6812f068e131c26583b508a204bc0d1839d00de0a442ea805f0702004c0e2816306c603340188377071a396a018c3111c2600c473840cd87220e3c10d406f825e175402f806f019a275c3b840cd8f0e2c92037c17902c60afc1c88fc480bf14640bb405b83e607b401980eb0baa0ef408381e303e2068c2f681bd0c4a0e7402f82b92262009402d9215085a10bc122829300dd017e0f881f30c4a07b401980eb03c6041c1ce86150c46175402f80cd05220ac426f84f9022201b428c890682230f442138255084a090c93c40cd8562081c149867f0b6e023c28c808506c22d145b5860316d1017e0de81b7057a0be40f881f30c4a07b401980eb03c6041c1ce85d5019a024427c834907a20954872841901a2017c37340eb89360cf4159898a819b1894019810703e607b40f181f1073a175406683d100da123c28c82ba819b00cc0f881bd036e07cc31282bd09f20b840f685d50522185431184df217a10dc3708425099a107c0428361168a2da45b5405b8c2a188c1de81f303da07c40d182b9056a03ac2659131224605941a486e700b60a44037405b80b609dc2258b2480df34bc6948d8f00323582025c96f0f2500ce02181f303c607c4019863300961e4c08880cd00dd04460218435032a460469a871106d20eb4109816302f20e3c38640cd83e2438a037c4750c720fa2019c04303e607c4019806f1fa64604085406f83e200cc0f9810b008610d48c08d3506d23b4c1f18fc8806707c402181f300961e4c01681ed03c61d943b3875f04b249a40668033021600b412c9225086a02bc021806f076e0f0c10b82950852100416984db0426044446981fe8223050c17487ff102605640e4406f861620b43e186b3051e0c94109840104ca1024032924a806707b40f881e303e635fc912802d05b2010c01987b5086a02bc08882150c92147c2f38d2d00de016c111827104920eec162843d028605141f18f9084470ff409a83b704d21e5c1e2899a842b163c2cc93068223084c20083f903bd03360f681f1005a010c0f9804b0f26078c3b282590ece49a46bf9225019a1ed4088857b0b1e166410a8225075a058c10942159f2639047668e911fa23f3c3098fc1009e1224013855106fe0bc414a82cd12ca09c2088c1f103c607b40f98033086a010c6bf87b5005a489416c86490a3e179c49a8d2d00de3904783805b01be3f047e688a7093e0afc10940cd877a07b40f8802d008607cc025879303c61d9412c876724d21d7c16c81a3019a45fc324851f0bb2066469681bf1f2639047668e911fae3f44114811100d2009c2c58fd500f6156433c87bd0a5d0336025876503e6078c0f880430f26163c2cc80cd260e084c0488255083e058e1bd81631ef9084e021812704f503362cc858f03da07c4016804303e6012c3c981e30eca09643b392690ebe033411188851f263f3c7e08e41045205bc1bf8733093e092a066c5990b1e07b40f8802d008607cc3c981e30eca09643b392690346018c06689a11f9e3f040bd8e40819b16642c781ed03e200b402181f30f26078c3b282590ebe1d9c11283ad09c643c4147810b076203341d1812706f6058e1c9837d2049049e040818e819b0a5414082d7061613c40b1404b805a0b640f981e3042a012c6eb83cf024e081c17c90831bbe06dc68f80cc824f39ac75380271dce01a40d183bd00f61ef43f48dd7005a084c0f681e320ae3f6411180630646049a1e7c04b1bae078c0f98d7f005a0b6402181ed03e200cc3da82ff1a6e377c6968fd880970f5470c8e811a76078c0f98d7f005a07b40f881a3079e012c76282231da9012e76f83790096009c10983d70fca470a1ebc16b02e23b2c77890570d52421a111c02d03e2088c17f810a87ab0f8c0f883cf0216372c01681f303c6468417f8ffb0b2e147c6968fca879f0e5c085421583e2144a019c04300660f3c021819f042a04d21e7c003058e0c0c414882b0fbe23541ea83cf08e90f561c38a4d023a0922019c03305290f3e1f4896507f500ce1db83cf0786085c01983f2814f029c93388e6878f35fc1d3d087014e16ca1d0cb4d01020e7659d8b2116a204745404389a3f2277a1c0c2f90b6e22041d0436d85b21ec21b0c0a516650d163098e4086870a448418292857f0de46d5412f85523aea048c2bf126604bc048433b893621f2196c2e714f50c76145819e862338141bc8e9e80fb28845768cdb199a01f460042bf92660afc1c2836d1cb90afe729837920010aee1b08efd07a900ce01983ba85671d3c87983ae85470aec4f7428b84da11ca13dc3ff0772064c08e8094842b11341ef847283bf08540e681091949073610a81df058a123c0e68cde83bf08540ef84dd09f2041c28d8af5090a279c11fc7131055077e66f82c5039b07346c68af4839b041c10a413b88ee136c39f82c507d207343cb8edb262e1a7c18385ed006a1a1c415882f0f9a1c4c428849d0936462457e8aeb013a077c1ee8335069e146409d81ed151238dc032839883bf17b457a80c7078e0f146a58a891c6e4cf20e6c3e905c60abc5688a15161249bc01a849b15d6073457a842b153e077c3618e370baa14646f741cd87d214640f1813b87d2143c09d82e105c60abc047876f15a21b9437585f1027e1aec1a385ed0d9a02742ad413b87d2)) (q (ReplayFast.packedGroup 6 0x7cc00c81df037206ec019810703da078c0f88075055e024c26c8edb00c5024e01981f103c607b40f98107001606ec0dc801900ea024c28c826d1616446c415871315fa03043be8b08812735bc049809b1615024e157809303be135c15782c7060620ac26e851b09822252049c33b012604ec58540938126026e1628d8d1f2e33e2049c49d1f2e126c2ea90eb10521f7c95f838b199501d608f810716862b7c17680751ade00a4049849d1f2e126c65c8cad19361b5c03285b103021f72049c1df00fa02163ec826e80fb137401f407583be13640838adf0a32145c13787d90f9a00fc44f802900c7495c01a403f91aa1f3426c87390b0a48cc1df8713112a32b420784f3104100660da800b0066041c0f681e303e2006428c8517007e011c0318ad9167a2104014877d194e16b448f806fa4de30bc26d8713112a328426480b709060cdc8418c6480c709b4541806310822be2031c2e5058a0c244158a6b09b61c4c44a8abd15e213243be908315ee2b342e285ad09060cda023cbed15560b141858d8d105630143898841181900fe01980190a2e146408f800b020e07cc0f681e3008e00fc3bb877d00c64b6c1b74063858a0b9c46b830916523084415882f105a16b46c687cd0fea1e9460a823902ea105404e80df03ad00fe01981f103da006428c81b5037600fa023c033003214640da81bb020e07b40f8806f007f210401485fd008e018c7ee803f1c8d01be420877d07be0b9446b8a8d161a0c2c2d6882f115e414a00cc0190066127401991090031017e59e8a7f07be2c7a01fc0df0ab5006600c910100650066019800b0676145408381b903e206ec6b781b503e607b40f181a309363e5c00c8293046608c414884410992420a018cf431cea036478b40198baa00641c5896b169100661c5801912d6325200cd24100f9002e02f80310066137c00c81bb07b6132c0f683d9036a041c0f181f1001605ac1a1857f028a269c76a8ded00e9002e02f80310066137c00c81bb07b6132c1ec81ed221606d40f981f10a3201bc00580630efa1d8c3b380850126455c01f8ff10ca63fa2049c33d19ad018e3be8342807f455c03186511fcd002e0f6801903760f64885823b007e00cc28c84df07b6017c03781f103c607cc08381b50016026c3b380930efa132c841803101d60e84053815f0a9a018c1178cd8814f03447b9811a813727b4885400b80661464420801903760f6401984df07b607b4885851900de00c408381f100160cf456b406f899606e40da82bd044e08a4987400b806614640f8800b00be00c426f801903760f6c26381ed07b2442c6f0819705620b8403780a7013608cc437930e814f00cc26f801903760f6c1da83d90aee07b488581170ec64baa04dc09b013a029c236859d08dd029e19e8c9709e602dc8dd409b8136046c87380b7014e0eb42368c96814f0d741af8c9680df00cc28c805f0062137c00c81bb07b60ed426584c707b215dc0f6910b036a041c0f981e303e2029c01f823b00de420c3b380d10126492464d863917d5029e3b182b10d0a045c841877d01a20a449248085193901be00c81bb07b215dc01984df07b60ed408b81ed0d4e442a031c64f22ad017e019801903760f640f981ed00be03ac2ea405f8aee029a018c01903760f642bb81ed0066041c0f981e303e20dac088817122161f4426f81bb02d600c4037806302ee122c02f903e8063137c28c816d0062018c73a905920960de43279039022a416a0bbcb6b15162d1408e8b2682db3bc477383911c3104460f6801903760f6401984df07b606d40f981f102ee05b2037c11100dd05de1b5857702e3029c2ea416d899605ac1a180651c823914725838d0a32390a00cc03309be00640b5c49d124d05965ff808915d505662e8922d0ad20f62053c3a7014d051619e839c822b35fc0e9817f0b32253c1ed4111822238441c88ee882230e3c1c68e1280c738dc03181da80df383c77183931dc1018e71b85ab01122c9a02fc4010063076c544402b80b60ddc7364019877a00cc08381f303da078c0f881a301d617540188ded00de00ac088809100be045400c8e0f06ee384a00cc0191cca38147158375106a39b42b0842d1ce500661bb80630032380a08ace5d1c02383400c8e2480bf024402f8115019a0e44188842d1ed63b7441a8561206d045603190251db2006474e405f80be0de41bf8ee282232a0459d826d1641017e1f1806302f60fac824402b80de37b42ea802b0f42018c02f8171204a0fac771405f9bda39641f58e0e805701bc6f685d500be00ac0888e1707c23832088c1711dde0f8476e402b80de37b42ea83bd03460444015817107c63a7c7e28dbd206a01a4149829104ae096c03d82d9057a1ef40db88a90aba40ca088c3e307ca397a037c1d31a7e166c09f405f9bda12c46f685d500be146476283e31ed9017e02f806f07c63af406e8eb280df37b47b480dd1e41017e6f68339022a382a018c1f303da00cc07585d5032e137c0f181f1006238c46d28291003a146428883430ec206dc0cc813f07b6253429884c700260e040e2805f00de12c40888f4907c63ada088c16f1d7e0f8c7b5406f80de04440b68e0907c638ca088ce1307c63972037c16b02e23b1c1f18f9e80bf018c7d192b31c69016e0b180cd071a0dd472e403183e607b401980eb032e) (q (ReplayFast.packedGroup 6 0x49bc232402b82c6016c066802b1cb5011e01a8121178d00fe14082cb085609c2019c4390806363416181e3069500667ab8f1f01ba388a007c61f11dd002600c81050012085c0058329001e18e423d83bb065217fc021864b0ab61b4404e840107720cf4891813d07b1006600784db007e0b9401981050016010c325911b1a8645e48aa88d7105220ac246868708fa107485f87cd23122734051809f0032049c31c82cf00d2021c10c403f801e0024005911908f100ce0079119001e00cc00584db001211e417280430c96446c6a1882b105e12343e688af2312027491e8167024e0a841864033801e00fc0828009001604642ff8032807f0414005800f07364ad4194403389b60b1c3a3855b11be02943d5911b056d0066192800c801310d4057800f020a010c3258009058e00cc01f84db03c60d9400c83d305c6491c3cb8d25105220ac41785ed0d0e42fc43587cd10a2462404e83dd066a0cf40e18127083a10041a784f10902114c1ca84b30c9a0fb2019c02d086a003c004800b0066491c357830b1056235427183490156099c462403f801e446400440338086192c24692db24650026082800f086a010c325803f0776491c00491a306e21abc0a3863300660b4c26d85ff10fe236c83988af0802195c1dc85a513850026007810509fe00fc1dd804301d2192c0058329023217fc2ad809d09c6011c0ce80530f26056c01b91250b2e353418b86810cfa0022029c19d086a010c130815d02ce4b9415683b9038a102c11b9235043e1702023c105001e00fc1dd800b065217fc43f88db115e10d417d81e5052a05440ee86330c8e195c2d685af07660c4c1dc403f820a1604019c1e306510066325848d09b64aac46f87ab01ee108c250400f820a010c325800b0032003c3c991a1006600dc4e94033a24a10d48d091d30016010c0f2803722ea0a040698138801f041402183c300321084171800b0696192c00792c902ba113200cc04309fe002c1a5802d020a0f0c32583710c6600644b781ad028211cc0c6805313b10066021800b069604141e1864b0846113421a80bf06e2496c8d1879323421bac1a890cf001e19848a983a88017017c02381f100ba00a401f800b0066041c0f6801915c22b6453f85ad0bfa01f200cc05f008e07c402e8029007e0064005803303e607b40f18075167a01bc28c849b00c501be26e8b3d194e16b45f688d1237a1f640c5806e80eb017c02381f100ba00a401f81ed03c617f403a8bf5163e16b403ec3fd030901d61ef803e80c7175400ec20f003a0a4431a80d480bf43a4019405d806642c40198047007e002c08381ed03c607c402f805d00c62fb45fa84d90eee3e5c8938bef03362f3a031c05d00c60f7c653406380ba0f2c17683df185e02943bb92c51f2e328202ec05d01422b6a02ec445154e13e43bb831912b22b24148814e808f00fc00c800b0066041c0f681e303e20b1403184e105ba029c02380750606363441687a500fa017457b85ad09061ddc39e407d814e0b14181882d0f4a20bc457882b0f9a363416e84d904721eb476d809d00fa017456285ad09061884429870280fb04b403e912680eb029c2af8a8309b23b6c1e58a7c808f029c03a80d901d6011c5a940eb814e136476d83cb01422cba06cc2c514f62a0c54284d91db629f489c882b0f9a026e35c900d047101d603a80d90142026a06cc0a115e1029e170845081431ddc7cb409b89b2215c76d83cb157d01d616e82c5241e20ac3e680750472027404d82e709b23b6c270805d108211dc28c8759224e1a1c0d78c5281370b7427084f71f2e105483a874b054606fa03ac2dd00ea011e247826d008d01d6270805d19c21ddc420875908ee1a1c0d74063858a00fc00c800b0066041c0f1806309b60c2c950882b0f9a23548c4892b013a24f403a8abd0e26363462240638016078c0198107058a04a418188290fbe018c57c88d11819018e00581e303da07cc0198107003200fc03182c502520c0c41687a5105e22bc41587cd09b208e43d68edb013a026c55a8ac701422c0427c80a7161a03063be8f64814f16b424181af0e061a1c363836d15a9028608390750d662c3431c86208137018c09482c51b1a0c0c41587cd0f5a20bc45788290fbe026c27a88d1223e30542de8be8813718cc6bf83c701261ed42d6812f0136083c00e8635011d026e3be82888127195c1e2865c80c702140318b5901422ca2031c4db2542235c596806316d10216172832c807f00fc16e800b03e6077c019810703c607c40428adf17e61ddc17684d909c21d6435c8f97006a4ce46564085801607cc0ef84d9003200fc019810703da078c0f882af1db600d489382af09b23b6c01a812d058a0c2441587cd0472027403ec92505221ae41b6403f801607cc0ef80190066041c0f181f1007e2b7c58582af058a135c5358035060620ac3e6823900c7027403a403f83e2024c01481ed03e6078c01981070016018c0ef807d0a32145c01f808480fb2d0c1768f97195a1b5c3ec847100fa39ac773849b00ca0592049c1f303e2078c019810704da018a03ac2d922f2350c343850480c72ac45f98c1f05ce0b141818d8d10561c4c6084019801600cc08381f303c607c40dd801903be018c5588bf305ce0b1426c8edb060600d46c6882b1822137492b8415091e225460f40638016) (ReplayFast.packedGroup 6 0x384055805b010e0b0c6c680b90456014a05cc8a1199e09cc65f40ab803e13e402d808705861ddc28c8d8d199e105427a81550e12014c057908e80f3007c830805b010e0b0c27a80ab0eee01e2055c01f09f202ac7b2807c81570bf400f906100b6021c16180ab18821d4403cccd91ac601e490740ab85fa007c27c876d0d7e418402d80a50792401402988a11995029e02d82e72592021a007c00f027d016e043801f09f2418417e805915d6016c577877709c21d443b68abb0d7e108c572867700fa210423b8fb9039e1a1c402805280c7018c5d6408785fa007c27c8059058a021c3bb84510ea21dbc3b68a971702165c32282e709ea1b7c0aa88b100a6185c5d34087810e002c5d74087803e4184043800b1759021e02c800b00c7018c54b4079810e20aa02cc107003f010c0c982c700b20ffc00f8d8d0825007e02c83ff05ce007c0218193058e01e41d29161012901e620a801f0dda13ec2de88a100860c043c98ed70926032c4fe4059803e468c00f812703d60254172804303260b1c183882b14d61e5c05e85ed0172003402c83f70245007e02181930602014c17190630f2e20ac2f681ef024e007c006812300f2025e0058058801b0f6400683470a39007e00f812680fb030c03e8109193901f6061807d020e2bb203ec0c300fa3e5c3c0877719ae336c005806280fb0b1403e408799961c4c66c407d9b1a333203dcd8d187901d60408c9a80df2e049648c3a80d31afc28c876c80c70b9c163830901c2255c02fc2e7105220ac3ef80f880b744640058a9680a7014c631805f1596016c63b82c70876018c35e8c7080c7014c631805f1596016c6b18c7680bf041c21d405b887621040298c6308760b140838acb1b1a123c6384053821210ea028c04308e6058400581f7042e11e401b800901c211d2027c75f25d617c2025c0970785012616382d1065100ce021804b078600cc0cf80370092013c1628421080602ec17191a11be21afc23984a903ee0a02027c033033e007c01b40498066067c01b801f006e012c3bd846108420f0c1718403058a02ec363848307a647ec7d38829105a160c43587c30f4a35f40729021014601240b7855301e20bc2025c033008604140cf4033806e07e40258037008600a421081f705c6010c140804f08061b5c3ed87df102e20a405a82e3008600cc1818473052e0142027c04308720a2a025c0430842012c014828b04560b0c0f1820080971e0c01bc04b03d2013c1f480b505d600dc09a84f51389013e0828135009607a41db82e314d600de01a803700a60b5409a804b03d2013c142810507d20bac16980630fb21b5c4dd840880a7012c0f480b500a5013e029804f0812074416a804b03d213ec179805f00b61afc3b6831f00c6017202fc2d30269016e09a805b08ee122c0c788f103be10ac02f405d8fb2364202dc13509b6012c0f482eb05aa010c4648e990d0e027402d87cd11aa16143a385ed00ba018c03482450016286c24640698bda012c0f482eb026a1ce40fe8d2d0f3a069c18a4063826a136c46a87470f9a161402581e905d61ce43f681fd0f3a069c02fc00b0629017609a84db11aa1d1c3e68585009607a417582d50e720a0c0f687ed062a07f48ff405b85aa012c0f487c1102a231c072825104a61c0c0fe816f04820a0c132404f80961114082803981a204c201bc1350086012c0f483b705c60b1c01c8037081202ec02d81d10f261b1c1e984831fca136c34f931723f620b47d38e9909461a3401785830f863b541b580e5009e262202dc043026a0edc1638039006e102402581e901760b8c39c84670de62664414882b00b621ac26d869f262e1e5c2ac81ed062a12340d385f725321e740c7820309e212041a7869708b222cc365885c806f04d41db804b03d2266402581e9105220ac3ef80371b220fa201bc7cd009607a41db82e3026a1a7c8c48687013a0174005803680bb105427d86db1dae124c399846b087e0e7c8904039806a00e4204804b00ba0a1c0f680370215017609a84fb009607a41db82e300860a4436d90e307d203a410f918105fe26643cb882b0bda10544b3897b08d6138c3f8835910da123201cc035008604d41db804b03d202ec22282e300ba1bcc26284830f260a443cb869f07d23a642f6868701d2460427f91a1013a352c2cb86f1091a105c271803880bb00d40e8828700b7099402581e9017604d41db84db088a0b8c23389990f2e1a7c98b8499105220ac2ac88130f9a4624051809f00b61b243658697116622dc42e87bb0bee17d403d831500d2078c14d822080b700d409a82c7009607a4171846704a612a41288149044207f410183830d2e0c5445980710f29012e016804b00be0fa2025c05d03a2012c105822080971b7402582f721da050402d83b705ca010c00583151f5e06343ff81cb0c660dc202fc05b21c50176021804b00b9016e021805a80a704141f4404b80960edc13f81d10086014a025c135058e012c1f483cd00960fa409a8043058e0c046c6840911423b5c3c9404b886a04d4021830104c6097c8d0804b256a00d202ec053076e1194379879321c60fa49378035043a22841b891a124b6102435f848311921a1c21a80af1d32027406b8243062a053421583510399014e02d80530069016e08283e903ce09e410382d508ca1fb43ec838680a7)))) (q (q (ReplayFast.packedGroup 6 0x34010803922e6033c0274039805a01f400582d504f200340958ded009d008603e802d0256013c036845f1bda0cba006c207113a42dc865400580ee00340108005006e0024019c495007100860028037001200b400686d50dba0082006c063000b00b40f5800d04fa0012006c1f9021603a43bd800b03f2192c019804903d6121c182882b11aa036c16582cd07ee48cc13885ed001903a60fc82950ef6036e0f581c70a5222441cb802b009e1c6416440d983c20dcc2198de10dca14e2069c66522a5020e116800b17461ddc27c80831082034c1b988690c8a035a041c777045a020c06bc5c317e9034e4c7877709f208b427086bf01a632bc22e86e90f0e47e416040d398da13cc1e49127186d033630f85750ea9032e76485d680cf0dac033401187320042063c3950021030e2d780108183100400840bf8916004205ec385002102ee23f801081730de400840ab87220042054c5b10021029e2d58010802713ec0094017802e010a04bc1070011025627d80a881231d44021408d908211dc185882d0f4a023424d8010811b1ddc2d5884f0e0a1afc343808f010f0aa4852407fa31233e203bc07f11c60ad434c86830efa13ec36d807709ba276c20a8d7f071102061fa84af07e101fe03f802c80af1f4c02b406380c600da03fc07f01021dec01b89bb00c502062e4807f1376042a03fc4fb0db61df450a84971ee201fc16f851a80ff1b6c4dd877d092e1a640d988e305620aa403e8287011a060c11e407d801607ea03dc5ad021a1bfa03cc103018d01d64cb81a501b6037c710406d80da0ebc008406f880e0042034cd650a35019629f874b1f2d018e004810a80bb0d3c0084059820e00240f5803680a70194008402b875a00ac008404f87520244008402f88b212b422b401f89c6136c46a88952466131c0874011803e01641dc8079193e004464b806315ae00bc45080530e260172017c01f00b20ee40088c97091e442403e806315ae105403c8c9f09f249bc3898c2d0fb200bc4c084f511a2447c5f58053009e1bb487e402f803e016403c8c9f192a10ac0174011803e01641dc807b003e0164008806f17d601a4468406f803e01641dc801120c201ba034c7d90f9a2304017c00b1731004600f8059192a0ee427c80110fb21f6c3e1881721661e9401780c100f9016e06280d4805f007c02c848300f2327c16984db0f9a03cc04e80f5005e235427883b909be48cc46285ed0d0e1a341ee834700b6192c3c0906117d60f6c1da886900a61b1c05d84590e061e14072835506a60bc202dc059003e01e464f82d30f9a136c079809d11aa48cc2f688c50d0e120c9368c2d0772137c64d887f1732352c59d85ad0e061afc363805301aa084428c88948023007c02c83b9002202dc03d4011803e016464a8081003e01641dc801120c2041c5f588d115ad004602c801f00b601f424184f100f2327c1dc84f913c6326c03a8ad7257e1b5c4e5801117d60a7c170807f03c62e6443f85ff11a6236c6f5855b115e00bc04f879f00d221ac278845908aa0fac1a983e307ce104432a85df0419020600f805900b601f424184f10772137c2228079193e13e43f58c9b24de30b403a8ad70a364afc36b89cb17d60b840f18b9910fe17fc469855b10d602747b78347009e1dc435f8b2508b21c341f586d080b7007c02c83b900b601ea03cc01f00b2020464a84d907721ddc8938c2d00f211dc2478c9702660d5c0298ad7032201d203cc01f00b20ee43bb84f900f1020600f80590772210400f80590772263c270877709f2449c247849d185a325c03e82a700a603541b986170dd602048fc86de8103107c688407b820e2b5a037cc9b00b2007c0318ad707be16040378bea80f3007c02c8189077101be0f18b9880c7007c02c81070771016e68a8a1500a5016608481f9024e0ffc02c805300ba010c0c9803711aa21fc04b40598086064c26d812707fe079c04a82ed00b2228420993390dae113c05e4059824e0ffc021819303ce02543bf807d24de02f416a8279040e1fb448f401f80de0164040805b00f2007c5fc826d15c9007e0438063003e21043bb857f058a13e402c80810c96016c247807b014e2a5c0e780530ec203541b98ffb0b2e04fa053c063003e210424784770eee15fc02c805b12d22ea42e18bfa80f70164040807b157501e6037801f00c61ddc02c808100b6029403c857f010e2e045e885c31575021e03183cb003d01e600f80630eee449c61d406f858a007c031877700b202040058423152e0b9c184882b0f9a08e405291271701018e02c80810c9601bc172807908b6002c031407980b202041368aee80df0164040805b1552300c4bf89e700bf0b9c22d805e80b30164874801e80b301f400f80590eee021c7cb8107058a0c0c41487df00de332c36b8aea80df007c3bb9127203e0eac0c8805300f2073c03740598016425403e805b010e029c0558bff00b2047457540ab861220ac46a87cd10521ce400f84f909ba016c3c081071f2e146c2c2918924662314089809d005e17b4343868d0d1202ac54b8aa915ce0fdc03885f70352027c57283dd057627443fb8f6c8157016c6b1811d17f5029e00f8cd90f02041c7cb8aef1b1a333a043c2e500b6007c1738107155101e600f878d203e041c54b87d71f2e2e046918ba880b7029c043805b00f2) (ReplayFast.packedGroup 6 0xf2007c08b007e002c00681eb154e07dc53f800309f21e0406790ad15c202ec02980a9001e039426880d506e63fec0628669000e2b62007c7810f821f143e687f525de05cc56c814300b62b22006c00f0106022c01f800b001a007c0148adf152a10ac56c80eb011600fc0058a950bfe00ca00fc00d001e022c005801f00f20c2c41588d524662a8c0d88af8803f003400f830b105e2144001800f0106120c222800b01d6029c02e806301820cd4063401f801e022c0058a9f161604ec215830b03be007c415400d8abe003c0418483007e002c001802905a649bc0068ba1006a10ac0ef802f03ca0bf45a18031093623c2018c4f90de611142ea80ad0152017481c8519205500be21581df09f21ce405b84f300fa2fcc176818d257e46ec3ec87db013a235400f879d2166231424d81fd0d0e250402e817d0c6600bc1548f4a801b003c01f80290016003401880372466234c3ef92bf16e210ac5f64031801e00fc014800b000600c45b892bf0fb21f7400f87a70936022431c80c100a100c60018083007e015c00780290bfe061407580c0801b003c05b84f30106120c018800c807b014c0724031801e02dc01880828067029c0608184801b079401f80290016000c31680372466234c46d87df115e03ec88f800d02022cf2006c4f9246623743d488db115e1bcc215800d171a025c24d86331e82400c7ee4031890603ac22280a700ba030404080b3107a00f2007c033016e13cc0188083011600fc00188410eee138424186f3088a449c24d80cb01aa1afc37286eb00e6003c037803481970a34224406f814e120c37986bf019601cc825806f185d00ce01f80310116000c3bb808315be120c22288410936017406080a705760202018c08300160b146c68483088a022c001830b105a1f0c0198777224e2a44052803114cd00ce00b803280d3030432f403381060b14185882b0f9a230441687c3105e22bc6c68483088a00cc071803181ce02bc379803f00061ddc01888410936036c02cc0150eee13e4270884100d23f642178d670ae2016206dc77709f2138405580bd108201a42178431055240742e68754806300fc0018f0d1e2a15c424d803101563c4a019c08b000602740528035157a3a340608032802f1ae400b406387b242f40a588fd076a091c03181168107020c067d0e90005020e01f808b01062b8400180cf09c2002c5508b0908462bdc06d81e50c06486c41687c30eee210489380cd019211dc562861114ce21a412640db8006022c01f8ae11612002c550842315ee01f406d8ac523560a4c50087771ebd036e00182db1309033e04580831612002c5508b0d10fe237c3d5803f01160c2c57040838abe00fc04180db019e002c5d180eb01d2079406b40eb8016000c24d813681d32d142ea80c380a6030c0608e6481b7033c005803f0abe2e8c2c08ca68107157c067803f00162e8c00184e10eee020c42080cd0936329c037824e8193000c83c81a10191033630f8347019a1ad477585788097012c5268bca819f00fc0058cb9178e075498940c98006137c6f0851a815b3bf45928770812f2c3c5d082a5174500e601c8bc8812713dc2218f9d0e0d022e0838002809b2ed422d8cee806f00fc005802900362e842ff829d03bd001e01b8e70800301340778307105620a439c87970d3e044c2ac868900021e7c00388a5040a207c0ab88210bba069c1df8608805b02fc0164081a052408c465902480c71594027405986ce013a02bc5a5014e126c0a9405180ba0202025c2c50092077c195906100a22dca024c2c50092012c41540518836041c54c404b8656025c54c8d8d17621c4c2478841176d012689b80971531010e02b89f8807f042400140379cca0f1470240338eee029c419402d81521c0a010c1eb001600840168bc8804300840f581df248e000c02c8033058600b4585920f10521f7c17386d719f2123c20a8061002500ce17a81e7006500860f38021005a00a2010c00b03d6016417a8021006e024401cc905161500de0488bc880430bd40f38021006702440144021805a0082006c06f001900b617a809080430ef402c81e503d6000c00582c508462c7455182e70612266c414882f0fbe22bc27c81ad179616b409280930c6616f498982348013350c8bc85ed0d0e287a002c0c10186197a001c00503ee00dc00481f503ca010c001831d0051000e00281e500a2002c0fa81f7006e00840048003015a0fca001c00503ee00dc00481e50006002c0fa845b0043002423e832904020cc4162800300be0c22006c0a70cbd0016002800b001a07e40f58021006600b40e384350a5200e4024808b00860a4401f40498072022c0218263007f00fc025830b105611c41a24039808600a42398e8b069500ce00684e3038e161c21a85291b120f6413583690386128c015402d83d607e422383bb058a092489c8829102621ac13881eb0492071c21a8529015e1afc0458785087a0324131840d0592120c017834d009d008600283ef001b00340b08062801b070403e831b0382003403e8037001200cc010800b006e00240e0807d001a00cc01c83c1005900e600482cb0b860a62016c1c100fa0c844d34021882a002c016807d001a010c2c485d509220bcc27d913d0ad626042b2803f091a2c52006c02d00fa0b5401b8009001604ac13c82ef0412)) (q (ReplayFast.packedGroup 6 0x2c1738cf719f201fc5358585013e028c03884f501fa447c00080fe801b077c0708af0801700140058009000e022c54d82c5241e20a43ef800d03d623445ba400d801600141628009000e022c54d920f12ba2eec0068b85002e017c5df400d80160014004800701162a6c173806b177e002c0038009000a000c067808d17790016003800b001200fc5ce800309f2033c6578005195a07dc3c08013167e42b40148053085600440548e7519420a4433480d8800b002401f8007019e000c00280290eee2104893849b1862030402c80a51e250016003800b001200fc5ce85ff001a32840458adb0006170c43f855b17de236c04e81e5115e3a340028b3e801b001c0058009007e2e7430080cf195e022c56d800309ba140c1fe8bef03ca0bf459f84b7115a2354441802901221ddc0064013967e2e7426e87d70f1a0036618829325720aaa004c031000613dc004906509ba000a004c0030096145c20a8003005e005427b808b007e002c03b800d0026002400c802915b2006c5cd85c32466156c5f688d911b602740f282fd0f4a22bc83a8b3d0d0e01ea00cc02f00960054018808b00160b141858049105220ac3ef88d5003221fc57c401989ea1c2488f80af00aa16f488c8c8080132bdc65382e70011004e005802f0c5a00fc00a80310116004c1fe802900360b4c44c90411cce3b9431980df01ba0fac2de8f111e723aac813401387fa022c00582c5061620ac3e688d5149a1604551823909ea027438480af00e90036001800b0062012c017801900ee005427b8013001a0074015802107a2008c0128137017d009601590431cc63b84751903f022a07640228027014e169c0e08fa1231e019a011c00b006200bc00a8137018100861ed84cd066617b40698629056a00943b88469004203041a0835b1a5500866e780dd1aa100762b480b108d61d7c37d8787076a13346988d8a803301b400e83d8802700fc00a80310016000c0b4807d012a491c00c801322c64224036401382d22274009401982d20564061401382d20d0419f80130b9e0a440498e30802b01dc019830b105a1e943e18031004210540018019006a13dc01180bf14ce02bc49b8f870d7e167438090db0d0e005483a40338062008420a8003003200fc01a926f0065008e025830b10561f340058021006a00c4052823903be254c09b401980061374045803f006a002c0068047178e32e4584816905864a84149803b094a09d400c4021882a00c4001800b011600dc01e804b0072260403084f70042495c35c85ed00ca026412a80ed00820094011800d12f602fc45f8dcf0156376a010c003006e0c2c41587130116002c5858bc9064e13d460f825d0042324201cc41509ba077c021803880973e5c0014039861608fc01c4043a4ae1ae4187403d811600c4001800b061620ac3e6804303be1c4c04d8038806f1054018800b006e077c01e80438d6e04da01ec03f01162b7c65c800309ba002c05f803d03ca2fcc0448ee11d9e384405581871dd100f62ea8b43007600ac8698e28806f00fc0058ba10062000c2158033908200a2008c0111c963f6405c80ab1f962d3c7f74031891e000a00ed0bd0bc6182a008ce4b1f7e02f47ec400d811600fc005800d168a2b845d181f703ca035c65c400d800e000c00681f70f020042006c00d003a00c40058bc7064e3072018c08b151607dc584401d83d607945b340119f2e2d7a006c08b001600345508b1b03ca09b45bd400d80224464006808b003a2c32008c011005f0284001401d8586483c27a832710521f7c88f8b3903ca2f9a008c00d000e022c0058b5f15fe2ef464381e5016a010c609400d800e022c005800d16be2bfc5de81e5001f0c9c609400d801a000c45087770dda022c301800b001e2a8422d8b0c801f0c2c41487df0016003c4688b7a801f000c1938c210c3a233a006c00b03ca2c6c0458a8b000622843bb80e116d5002616283091056235400492c9009a077a004c04b178d001e00681f7011600fc008800703d6021400782c7019e000c0058d8d06062a2c53c882b12b6136c21587cd14fa03cc541809d003e0a440044011819e00340f581f70006111401f84f90f021374856851b00a623dc017801106e619a4027833b003900be3c084f9088a42b402988f70022007e3c0805a80230a4402e8e3e801f001c00780cf001a07ac045800b0022180c5508b0d25920eac57b4011800e007c00680030f0213e400582c5001e07ac222808b090600bc0948aa306064b244178af910a242b4054805d00a623dc0088e5d066a19bc1ec402f800e0b14003800d00061e040f5808b001600bc26c8031151e0b9476d87d7152100c60d892c9035617b417290bb154900be001800d0f0213e41d58483000e07ac045893d060620b43e190ad0322171401e401f801e001c00681eb03ee022c0058085151a29e496483ab1505003e2af8007801a000c3c0801f0de6000c00784f3001a07ac0fb803f005e126c27c80310dae4afc88f82e113722f7c96e808f0ede014c7fd80c50cd2001c5f64031801a000c24d801f0906003c05b81eb03ee1114045803f00161f643ed87cd0f8600f45878b1f11822cf415d8941011201743198eb501b20342017d1010005007e067800d001e02dc00184dd03d607dc01f8b4517ea4afc27c87810fb6146c85687c308ee) (q (ReplayFast.packedGroup 3 0x1c004801501d6108c0064015800a022c003800900020c2c41687a5105e22bc009800309f2002c05f80a70e061afc00a8b01064e030460a8d1d0cb90056053830b105e22bc2ff8068801b0034671401380020014067800b0116001c00480030026005400c80bf002d006657f890519c1005e3bb84f9014e0c2c41687a50e061c1435f8687010e1db200ac9430005004e00b80030eee000400280cf0016001c00484dd019a03243088869011a314c0e78c8680030014005808b000e00240018afd05ce4b240ef80010eee005c01a81cf064e32141398c108003001416280cf000e00240458afd241e20ac3e688290fbe) (ReplayFast.packedGroup 2 0x8b000e002401f8005058a00040f58857001a0c0c41687a503ee000c00592c90f0213e485686f300220a4400f80d516a61afc016400d819e00140458009000e00040f5800b001e2bfa000c00b000a0024003808b019e0004009800d15fe038467d400d80260004002800b0116)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34871 : (runProg 6 (evenMask 217) (s34871,get4 s34871 0) p34871).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3907 := (m.poolC true [14] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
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
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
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
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h28 h39 h64 h72 h76 h80 h88 h103 h106 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s34871 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3540,Z7735,(R u1 Z7 1)⟩,⟨(R u29 Z1266 29),Z4539,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u39 Z2036 39),Z5548,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨Z2750,(R (R Z6722 u68 68) u70 70),Z2750,Z2750⟩⟩,⟨⟨(R u39 Z316 39),Z3739,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1448,Z5198,Z1448,Z1448⟩,⟨(R u12 Z2251 12),Z5678,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u113 Z2933 113),(R (R (R Z6900 u64 64) u70 70) u71 71),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z750 u13 13),Z4214,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1606,Z5301,Z1606,Z1606⟩,⟨Z2435,Z5866,Z2435,Z2435⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7214 u64 64),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u88 Z1026 88),Z4386,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1829,Z5433,Z1829,Z1829⟩,⟨(R u49 Z2578 49),Z6430,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R u127 Z3298 127),Z7552,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3593,(R Z7762 u64 64),(R u65 Z32 65)⟩,⟨(R Z1333 u28 28),Z4577,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u106 Z2165 106),Z5584,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2778,(R (R Z6771 u68 68) u104 104),Z2778,Z2778⟩⟩,⟨⟨(R u14 Z465 14),Z3800,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u29 Z1476 29),Z5219,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2285,Z5719,Z2285,Z2285⟩,⟨Z2976,(R (R Z7008 u64 64) u70 70),Z2976,Z2976⟩⟩,⟨⟨Z894,Z4243,Z894,Z894⟩,⟨(R u88 (R u80 Z1652 80) 88),Z5330,(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R u49 Z2493 49),(R Z6014 u68 68),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3092,Z7311,Z3092,Z3092⟩⟩,⟨⟨Z1091,Z4427,Z1091,Z1091⟩,⟨Z1852,Z5460,Z1852,Z1852⟩,⟨(R u113 Z2617 113),Z6542,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3326,(R Z7605 u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z3641,(R Z7798 u104 104),(R (R Z87 u68 68) u70 70)⟩,⟨Z1356,Z4616,Z1356,Z1356⟩,⟨(R u106 Z2187 106),Z5613,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 Z2818 127),(R (R (R Z6831 u28 28) u68 68) u104 104),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z551,Z3855,Z551,Z551⟩,⟨(R u29 Z1501 29),Z5242,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2318 109),Z5756,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3002,(R Z7090 u71 71),Z3002,Z3002⟩⟩,⟨⟨Z936,Z4296,Z936,Z936⟩,⟨Z1751,Z5368,Z1751,Z1751⟩,⟨(R u113 Z2514 113),Z6182,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3175,Z7378,Z3175,Z3175⟩⟩,⟨⟨Z1148,Z4464,Z1148,Z1148⟩,⟨Z1936,Z5499,Z1936,Z1936⟩,⟨Z2668,Z6582,Z2668,Z2668⟩,⟨Z3433,(R (R Z7697 u28 28) u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3684,(R Z7848 u64 64),(R u12 Z150 12)⟩,⟨Z1395,Z4700,Z1395,Z1395⟩,⟨Z2224,Z5650,Z2224,Z2224⟩,⟨Z2867,(R (R Z6855 u64 64) u68 68),Z2867,Z2867⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z3881,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨Z1553,Z5265,Z1553,Z1553⟩,⟨(R u109 Z2358 109),Z5804,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3035,(R (R Z7145 u71 71) u104 104),Z3035,Z3035⟩⟩,⟨⟨Z984,Z4347,Z984,Z984⟩,⟨(R Z1812 u103 103),Z5408,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2531 49),(R Z6358 u28 28),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R u127 Z3243 127),Z7522,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨(R u88 Z1229 88),Z4507,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u39 Z1983 39),Z5523,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u113 Z2708 113),Z6638,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3467,(R Z7715 u28 28),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3563,(R Z7741 u104 104),(R u65 Z19 65)⟩,⟨(R u93 Z1286 93),Z4544,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2044,Z5555,Z2044,Z2044⟩,⟨Z2757,(R (R Z6735 u68 68) u71 71),Z2757,Z2757⟩⟩,⟨⟨(R u39 Z320 39),Z3759,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R Z1460 u76 76),Z5204,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u12 Z2261 12),Z5698,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z2947,(R Z6953 u70 70),Z2947,Z2947⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4218,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5307,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5962 u68 68),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3080,(R Z7242 u28 28),Z3080,Z3080⟩⟩,⟨⟨(R Z1039 u68 68),Z4402,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1833,Z5439,Z1833,Z1833⟩,⟨(R u49 Z2589 49),(R Z6498 u28 28),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3302,(R Z7560 u64 64),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3614,(R (R Z7775 u64 64) u104 104),(R u1 Z37 1)⟩,⟨Z1342,Z4583,Z1342,Z1342⟩,⟨(R u106 Z2174 106),Z5594,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2782,(R Z6799 u68 68),Z2782,Z2782⟩⟩,⟨⟨(R u106 Z495 106),Z3816,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u93 Z1484 93),Z5225,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2299 45),Z5723,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2983,(R Z7017 u70 70),Z2983,Z2983⟩⟩,⟨⟨Z906,Z4254,Z906,Z906⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5338,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2500 49),(R (R Z6058 u28 28) u70 70),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3097,(R Z7346 u28 28),Z3097,Z3097⟩⟩,⟨⟨Z1114,Z4435,Z1114,Z1114⟩,⟨(R (R Z1867 u68 68) u104 104),Z5467,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2639,Z6550,Z2639,Z2639⟩,⟨Z3337,Z7612,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3649,(R Z7804 u104 104),(R u1 Z91 1)⟩,⟨Z1360,Z4678,Z1360,Z1360⟩,⟨Z2198,Z5621,Z2198,Z2198⟩,⟨(R Z2836 u103 103),(R (R Z6835 u28 28) u68 68),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z557,Z3860,Z557,Z557⟩,⟨(R u29 Z1505 29),Z5247,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2324 109),Z5774,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3015,(R Z7103 u71 71),Z3015,Z3015⟩⟩,⟨⟨Z944,Z4308,Z944,Z944⟩,⟨(R u106 Z1756 106),Z5373,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2518 113),Z6210,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3183,Z7492,Z3183,Z3183⟩⟩,⟨⟨(R Z1169 u24 24),Z4479,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1945,Z5504,Z1945,Z1945⟩,⟨Z2673,Z6595,Z2673,Z2673⟩,⟨Z3439,(R Z7701 u28 28),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3703,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1403,Z4711,Z1403,Z1403⟩,⟨Z2235,Z5658,Z2235,Z2235⟩,⟨(R u88 Z2873 88),(R (R Z6859 u68 68) u104 104),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4193,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1564 29),Z5272,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2382,Z5809,Z2382,Z2382⟩,⟨(R u127 Z3042 127),(R Z7152 u71 71),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z989,Z4352,Z989,Z989⟩,⟨(R Z1817 u103 103),Z5413,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2551 113),Z6374,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7532,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨(R u88 Z1236 88),Z4517,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u39 Z1995 39),Z5530,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R u113 Z2720 113),(R Z6651 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3495,(R Z7719 u28 28),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3569,(R Z7745 u104 104),(R u65 Z23 65)⟩,⟨Z1304,Z4556,Z1304,Z1304⟩,⟨(R u45 Z2095 45),Z5573,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2768,(R (R Z6741 u68 68) u71 71),Z2768,Z2768⟩⟩,⟨⟨(R u1 Z415 1),Z3763,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1464 u76 76),Z5209,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u106 Z2270 106),Z5703,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z2964,(R (R (R Z6984 u28 28) u70 70) u104 104),Z2964,Z2964⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4234,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u88 (R u80 Z1640 80) 88),Z5317,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u80 Z2471 80),(R (R Z5986 u28 28) u68 68),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3084,(R Z7267 u104 104),Z3084,Z3084⟩⟩,⟨⟨(R u29 Z1057 29),Z4410,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1837,Z5449,Z1837,Z1837⟩,⟨(R u113 Z2603 113),(R Z6514 u28 28),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3307,(R Z7579 u28 28),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3618,(R Z7781 u64 64),(R u1 Z41 1)⟩,⟨Z1347,Z4602,Z1347,Z1347⟩,⟨(R u106 Z2178 106),Z5602,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2786,(R (R Z6807 u28 28) u68 68),Z2786,Z2786⟩⟩,⟨⟨(R u12 Z516 12),Z3830,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1489 93),Z5231,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2304 45),Z5741,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2987,(R (R Z7042 u28 28) u71 71),Z2987,Z2987⟩⟩,⟨⟨Z923,Z4272,Z923,Z923⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5347,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2506 113),(R Z6134 u71 71),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3101,(R Z7361 u64 64),Z3101,Z3101⟩⟩,⟨⟨(R Z1119 u24 24),Z4449,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1871,Z5475,Z1871,Z1871⟩,⟨Z2648,(R Z6566 u64 64),Z2648,Z2648⟩,⟨Z3352,Z7625,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3656,(R (R Z7811 u64 64) u104 104),(R u1 Z101 1)⟩,⟨(R Z1383 u28 28),Z4683,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2210,Z5639,Z2210,Z2210⟩,⟨Z2846,(R Z6841 u68 68),Z2846,Z2846⟩⟩,⟨⟨(R Z561 u76 76),Z3868,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1509 29),Z5254,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2331 45),Z5779,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3025 u63 63),(R (R Z7122 u28 28) u71 71),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z957,Z4325,Z957,Z957⟩,⟨(R u39 Z1771 39),Z5380,(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R u49 Z2523 49),(R Z6262 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3199,(R Z7500 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R Z1173 u24 24),Z4494,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1956,Z5511,Z1956,Z1956⟩,⟨Z2677,(R Z6603 u104 104),Z2677,Z2677⟩,⟨Z3455,(R (R Z7707 u28 28) u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u14 Z255 14),Z3721,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1409,Z4716,Z1409,Z1409⟩,⟨Z2239,Z5666,Z2239,Z2239⟩,⟨(R u88 Z2881 88),(R Z6869 u68 68),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4198,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1581 93),Z5279,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z5853,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3049,(R (R Z7162 u64 64) u71 71),Z3049,Z3049⟩⟩,⟨⟨Z1005,Z4362,Z1005,Z1005⟩,⟨Z1821,Z5420,Z1821,Z1821⟩,⟨(R u113 Z2555 113),Z6390,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7540 u104 104),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u88 (R u72 Z1241 72) 88),Z4530,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R u39 Z2000 39),Z5537,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨Z2737,Z6674,Z2737,Z2737⟩,⟨Z3505,(R Z7723 u28 28),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3578,Z7749,(R u65 Z27 65)⟩,⟨Z1327,Z4571,Z1327,Z1327⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5578,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2772,(R (R (R Z6747 u64 64) u68 68) u71 71),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z447 65),Z3771,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1470 29),Z5213,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2276,Z5712,Z2276,Z2276⟩,⟨(R Z2971 u42 42),(R Z6995 u70 70),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4238,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u88 Z1647 88),Z5323,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u80 Z2480 80),(R (R Z5998 u68 68) u104 104),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3088,Z7283,Z3088,Z3088⟩⟩,⟨⟨(R u93 Z1077 93),Z4416,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1842,Z5454,Z1842,Z1842⟩,⟨(R u113 Z2613 113),(R (R Z6530 u28 28) u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3319,(R Z7583 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3633,(R Z7786 u64 64),(R u1 Z45 1)⟩,⟨Z1352,Z4608,Z1352,Z1352⟩,⟨(R u106 Z2183 106),Z5606,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u39 Z2797 39),(R Z6813 u68 68),(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R u12 Z521 12),Z3847,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u93 Z1494 93),Z5236,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2313 109),Z5747,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u106 Z2991 106),(R (R Z7084 u28 28) u71 71),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z931,Z4280,Z931,Z931⟩,⟨(R Z1736 u42 42),Z5360,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2510 113),(R Z6154 u71 71),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7372 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u88 Z1132 88),Z4454,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u109 Z1917 109),Z5494,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2659,Z6574,Z2659,Z2659⟩,⟨Z3372,(R (R Z7689 u28 28) u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3677,(R Z7836 u64 64),(R u65 Z128 65)⟩,⟨Z1389,Z4694,Z1389,Z1389⟩,⟨Z2214,Z5644,Z2214,Z2214⟩,⟨(R Z2863 u24 24),(R (R Z6848 u68 68) u104 104),(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R u12 Z567 12),Z3876,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1531 93),Z5259,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5784,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R u127 Z3030 127),(R (R Z7137 u71 71) u104 104),(R u127 Z3030 127),(R u127 Z3030 127)⟩⟩,⟨⟨Z971,Z4332,Z971,Z971⟩,⟨Z1799,Z5388,Z1799,Z1799⟩,⟨(R u49 Z2527 49),Z6278,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3207 u125 125),(R Z7516 u28 28),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R u88 Z1181 88),Z4499,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R (R Z1973 u70 70) u104 104),Z5517,(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨Z2681,(R (R Z6627 u64 64) u104 104),Z2681,Z2681⟩,⟨Z3462,(R (R (R Z7711 u28 28) u64 64) u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u14 Z267 14),Z3733,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1440,Z5193,Z1440,Z1440⟩,⟨Z2247,Z5674,Z2247,Z2247⟩,⟨(R u49 Z2895 49),(R Z6876 u68 68),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4206,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5283,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z5858,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,⟨Z3060,Z7181,Z3060,Z3060⟩⟩,⟨⟨Z1019,Z4378,Z1019,Z1019⟩,⟨Z1825,Z5427,Z1825,Z1825⟩,⟨Z2574,Z6414,Z2574,Z2574⟩,⟨(R u127 Z3294 127),(R Z7544 u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u88 (R u72 Z1247 72) 88),Z4534,(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨(R u39 Z2031 39),Z5542,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2745,Z6694,Z2745,Z2745⟩,⟨Z3527,(R Z7730 u28 28),Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3542,Z7737,(R u1 Z11 1)⟩,⟨(R u29 Z1267 29),Z4540,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u39 Z2038 39),Z5549,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2751,(R (R (R Z6723 u68 68) u70 70) u104 104),Z2751,Z2751⟩⟩,⟨⟨Z317,Z3741,Z317,Z317⟩,⟨Z1450,Z5199,Z1450,Z1450⟩,⟨(R u12 Z2252 12),Z5693,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u113 Z2934 113),(R Z6946 u70 70),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z776 u71 71),Z4215,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z5303,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R Z2456 u64 64),Z5869,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z7216 u28 28),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u88 Z1028 88),Z4388,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1830,Z5434,Z1830,Z1830⟩,⟨(R u49 Z2579 49),Z6434,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R u127 Z3299 127),(R Z7556 u64 64),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3594,(R Z7769 u104 104),(R u65 Z34 65)⟩,⟨Z1335,Z4579,Z1335,Z1335⟩,⟨(R u106 Z2166 106),Z5587,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2779,(R (R Z6795 u28 28) u68 68),Z2779,Z2779⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z3801,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u29 Z1477 29),Z5220,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2293 u76 76),Z5720,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u106 Z2978 106),(R (R Z7009 u70 70) u104 104),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z895,Z4246,Z895,Z895⟩,⟨Z1659,Z5335,Z1659,Z1659⟩,⟨(R u49 Z2494 49),(R Z6018 u68 68),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3093,(R Z7312 u104 104),Z3093,Z3093⟩⟩,⟨⟨Z1095,Z4428,Z1095,Z1095⟩,⟨Z1858,Z5461,Z1858,Z1858⟩,⟨Z2626,Z6543,Z2626,Z2626⟩,⟨Z3328,(R Z7606 u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z88,Z3642,(R Z7799 u104 104),Z88⟩,⟨Z1357,Z4674,Z1357,Z1357⟩,⟨(R u106 Z2188 106),Z5614,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u127 Z2822 127),(R (R Z6832 u28 28) u68 68),(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨Z554,Z3856,Z554,Z554⟩,⟨(R u29 Z1502 29),Z5243,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2319 109),Z5757,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3003,(R Z7091 u71 71),Z3003,Z3003⟩⟩,⟨⟨Z941,Z4298,Z941,Z941⟩,⟨(R u106 Z1752 106),Z5369,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2515 113),(R Z6190 u28 28),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3180 u64 64),(R Z7387 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z1160,Z4470,Z1160,Z1160⟩,⟨Z1937,Z5500,Z1937,Z1937⟩,⟨Z2669,Z6586,Z2669,Z2669⟩,⟨Z3434,(R Z7698 u28 28),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3688,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z1396,Z4702,Z1396,Z1396⟩,⟨Z2225,Z5653,Z2225,Z2225⟩,⟨Z2868,(R (R Z6856 u68 68) u104 104),Z2868,Z2868⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z3907,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u29 Z1554 29),Z5266,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z5805,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R u127 Z3037 127),(R (R Z7146 u71 71) u104 104),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z985,Z4349,Z985,Z985⟩,⟨(R Z1813 u103 103),Z5409,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2532 49),Z6362,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u127 Z3244 127),(R Z7523 u104 104),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),Z4513,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R u39 Z1984 39),Z5527,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u113 Z2713 113),Z6639,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3488,(R Z7716 u28 28),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3564,(R Z7742 u104 104),(R u65 Z20 65)⟩,⟨(R u93 Z1287 93),Z4546,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2047,Z5556,Z2047,Z2047⟩,⟨Z2759,(R (R (R Z6737 u28 28) u68 68) u71 71),Z2759,Z2759⟩⟩,⟨⟨Z406,Z3760,Z406,Z406⟩,⟨Z1461,Z5205,Z1461,Z1461⟩,⟨(R u12 Z2262 12),Z5699,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z2953,(R Z6961 u70 70),Z2953,Z2953⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4219,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z5308,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5966 u68 68),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3081,(R Z7244 u28 28),Z3081,Z3081⟩⟩,⟨⟨Z1042,Z4403,Z1042,Z1042⟩,⟨Z1834,Z5441,Z1834,Z1834⟩,⟨(R u49 Z2590 49),(R (R Z6502 u28 28) u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3303,(R Z7563 u64 64),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3615,Z7776,(R u1 Z38 1)⟩,⟨Z1344,Z4584,Z1344,Z1344⟩,⟨(R u106 Z2175 106),Z5596,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2783,(R Z6800 u68 68),Z2783,Z2783⟩⟩,⟨⟨(R u106 Z505 106),Z3823,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u93 Z1485 93),Z5226,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2300 45),Z5738,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u106 Z2984 106),(R Z7029 u70 70),(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨Z907,Z4256,Z907,Z907⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5341,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2502 49),(R Z6082 u70 70),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3098,(R Z7349 u28 28),Z3098,Z3098⟩⟩,⟨⟨(R Z1116 u24 24),Z4436,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1868 u68 68),Z5468,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2645,Z6554,Z2645,Z2645⟩,⟨Z3339,(R Z7617 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3651,(R (R Z7807 u64 64) u104 104),(R u1 Z92 1)⟩,⟨Z1375,Z4679,Z1375,Z1375⟩,⟨Z2199,Z5622,Z2199,Z2199⟩,⟨Z2840,(R (R (R Z6838 u28 28) u64 64) u68 68),Z2840,Z2840⟩⟩,⟨⟨Z558,Z3861,Z558,Z558⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5248,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2326 109),Z5775,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3019,(R (R Z7106 u64 64) u71 71),Z3019,Z3019⟩⟩,⟨⟨Z953,Z4318,Z953,Z953⟩,⟨Z1761,Z5377,Z1761,Z1761⟩,⟨(R u113 Z2519 113),Z6238,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3195,(R Z7493 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R Z1170 u24 24),Z4490,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1946,Z5506,Z1946,Z1946⟩,⟨Z2674,(R Z6598 u64 64),Z2674,Z2674⟩,⟨Z3451,(R (R Z7704 u28 28) u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3716,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1406,Z4712,Z1406,Z1406⟩,⟨Z2236,Z5659,Z2236,Z2236⟩,⟨(R u88 Z2875 88),(R (R (R Z6862 u64 64) u68 68) u104 104),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4194,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1565 29),Z5273,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2383 45),Z5811,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u127 Z3043 127),(R Z7154 u71 71),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z992,Z4354,Z992,Z992⟩,⟨Z1818,Z5415,Z1818,Z1818⟩,⟨(R u113 Z2552 113),Z6378,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7533,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R u88 (R u72 Z1237 72) 88),Z4518,(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨(R u39 Z1996 39),Z5532,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R Z2731 u125 125),Z6654,(R Z2731 u125 125),(R Z2731 u125 125)⟩,⟨Z3496,(R Z7720 u28 28),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3572,(R Z7746 u104 104),(R u65 Z24 65)⟩,⟨Z1307,Z4567,Z1307,Z1307⟩,⟨(R Z2107 u42 42),Z5574,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2769,(R (R Z6742 u68 68) u71 71),Z2769,Z2769⟩⟩,⟨⟨(R u1 Z421 1),Z3764,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R Z1465 u76 76),Z5210,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u106 Z2271 106),Z5705,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z2967 u42 42),(R (R Z6987 u28 28) u70 70),(R Z2967 u42 42),(R Z2967 u42 42)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4235,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u88 Z1643 88),Z5318,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2473,(R Z5990 u68 68),Z2473,Z2473⟩,⟨Z3085,(R (R Z7271 u64 64) u104 104),Z3085,Z3085⟩⟩,⟨⟨Z1065,Z4413,Z1065,Z1065⟩,⟨Z1838,Z5450,Z1838,Z1838⟩,⟨(R u113 Z2604 113),(R Z6518 u28 28),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3316,(R (R Z7580 u28 28) u104 104),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3619,Z7782,(R u1 Z42 1)⟩,⟨Z1348,Z4603,Z1348,Z1348⟩,⟨(R u106 Z2179 106),Z5603,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2787,(R Z6809 u68 68),Z2787,Z2787⟩⟩,⟨⟨(R u12 Z517 12),Z3842,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u93 Z1490 93),Z5232,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2306 45),Z5743,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u106 Z2988 106),(R Z7054 u71 71),(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨Z924,Z4274,Z924,Z924⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5349,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2507 113),(R (R Z6138 u71 71) u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3102,(R Z7362 u104 104),Z3102,Z3102⟩⟩,⟨⟨(R Z1121 u24 24),Z4450,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5476,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2651,(R Z6567 u64 64),Z2651,Z2651⟩,⟨Z3355,(R Z7626 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3660,Z7825,(R u1 Z102 1)⟩,⟨(R Z1384 u28 28),Z4686,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2211,Z5640,Z2211,Z2211⟩,⟨Z2852,(R Z6842 u68 68),Z2852,Z2852⟩⟩,⟨⟨(R Z562 u76 76),Z3873,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5255,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 Z2332 45),Z5780,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u127 Z3026 127),(R (R Z7124 u28 28) u71 71),(R u127 Z3026 127),(R u127 Z3026 127)⟩⟩,⟨⟨Z959,Z4326,Z959,Z959⟩,⟨(R u39 Z1782 39),Z5384,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2524 49),Z6266,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3200,(R Z7513 u28 28),Z3200,Z3200⟩⟩,⟨⟨(R u88 Z1175 88),Z4495,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1967,Z5512,Z1967,Z1967⟩,⟨Z2678,(R Z6606 u104 104),Z2678,Z2678⟩,⟨Z3456,(R (R Z7708 u28 28) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u14 Z256 14),Z3722,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1410,Z4722,Z1410,Z1410⟩,⟨Z2240,Z5667,Z2240,Z2240⟩,⟨(R u88 Z2884 88),(R Z6871 u68 68),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4199,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5280,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u45 Z2395 45),Z5854,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3052,(R Z7165 u71 71),Z3052,Z3052⟩⟩,⟨⟨(R (R Z1014 u24 24) u28 28),Z4364,(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1822,Z5422,Z1822,Z1822⟩,⟨(R u113 Z2556 113),Z6394,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R u127 Z3291 127),(R Z7541 u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u88 (R u72 Z1243 72) 88),Z4531,(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨(R u39 Z2001 39),Z5538,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2738,Z6682,Z2738,Z2738⟩,⟨Z3506,(R Z7725 u28 28),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3579,(R Z7753 u64 64),(R u65 Z28 65)⟩,⟨(R Z1328 u28 28),Z4572,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u109 Z2121 109),Z5579,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2774,(R (R Z6756 u68 68) u104 104),Z2774,Z2774⟩⟩,⟨⟨Z455,Z3773,Z455,Z455⟩,⟨(R u29 Z1472 29),Z5216,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u106 Z2279 106),Z5713,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z2972 u42 42),(R (R Z7000 u64 64) u70 70),(R Z2972 u42 42),(R Z2972 u42 42)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4239,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u88 (R u80 Z1649 80) 88),Z5324,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R Z2482 u104 104),(R Z6002 u68 68),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3089,Z7285,Z3089,Z3089⟩⟩,⟨⟨(R u93 Z1082 93),Z4422,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1844,Z5455,Z1844,Z1844⟩,⟨(R u113 Z2614 113),Z6534,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3320,(R (R Z7587 u28 28) u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3635,Z7789,(R u65 Z69 65)⟩,⟨Z1353,Z4612,Z1353,Z1353⟩,⟨(R u106 Z2184 106),Z5608,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u39 Z2803 39),(R (R Z6817 u64 64) u68 68),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u12 Z522 12),Z3848,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1496 93),Z5237,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2314 109),Z5748,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u106 Z2992 106),(R (R Z7087 u71 71) u104 104),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z932,Z4290,Z932,Z932⟩,⟨(R Z1737 u42 42),Z5363,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2511 113),(R (R Z6166 u64 64) u71 71),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7373 u104 104),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u88 Z1134 88),Z4458,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R Z1920 u103 103),Z5495,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2660,Z6575,Z2660,Z2660⟩,⟨Z3375,(R Z7691 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3679,(R Z7839 u64 64),(R u65 Z129 65)⟩,⟨Z1391,Z4695,Z1391,Z1391⟩,⟨Z2215,Z5645,Z2215,Z2215⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6849 u68 68),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u12 Z569 12),Z3877,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1533 93),Z5262,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5786,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R u127 Z3031 127),(R Z7138 u71 71),(R u127 Z3031 127),(R u127 Z3031 127)⟩⟩,⟨⟨Z979,Z4336,Z979,Z979⟩,⟨Z1800,Z5403,Z1800,Z1800⟩,⟨(R u49 Z2528 49),Z6282,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3208 u125 125),(R Z7517 u28 28),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨Z1187,Z4500,Z1187,Z1187⟩,⟨(R (R Z1974 u70 70) u104 104),Z5518,(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨(R u49 Z2682 49),Z6630,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3463,(R Z7712 u28 28),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z270 u8 8),Z3735,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1441,Z5194,Z1441,Z1441⟩,⟨Z2248,Z5675,Z2248,Z2248⟩,⟨(R u49 Z2901 49),(R (R Z6877 u64 64) u68 68),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4210,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1593 93),Z5298,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z5860,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,⟨Z3066,(R Z7204 u28 28),Z3066,Z3066⟩⟩,⟨⟨(R u88 Z1020 88),Z4379,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1826,Z5428,Z1826,Z1826⟩,⟨Z2575,(R Z6418 u104 104),Z2575,Z2575⟩,⟨(R u127 Z3295 127),(R (R Z7545 u64 64) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u88 Z1249 88),Z4535,(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R u39 Z2032 39),Z5545,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2747,(R Z6698 u64 64),Z2747,Z2747⟩,⟨Z3528,(R (R Z7731 u28 28) u64 64),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3543,Z7739,(R u1 Z14 1)⟩,⟨Z1278,Z4542,Z1278,Z1278⟩,⟨Z2041,Z5553,Z2041,Z2041⟩,⟨Z2752,(R (R Z6725 u68 68) u70 70),Z2752,Z2752⟩⟩,⟨⟨(R u39 Z318 39),Z3756,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1452,Z5202,Z1452,Z1452⟩,⟨Z2259,Z5694,Z2259,Z2259⟩,⟨(R Z2942 u125 125),(R Z6949 u70 70),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4216,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z5304,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R Z2457 u16 16),(R (R Z5954 u68 68) u70 70),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z7226 u64 64),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z1030,Z4398,Z1030,Z1030⟩,⟨Z1831,Z5437,Z1831,Z1831⟩,⟨(R u49 Z2586 49),(R Z6446 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨(R u127 Z3300 127),Z7557,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨Z35,Z3596,(R Z7770 u104 104),Z35⟩,⟨Z1336,Z4580,Z1336,Z1336⟩,⟨(R u106 Z2170 106),Z5589,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2780,(R Z6797 u68 68),Z2780,Z2780⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z3810,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u29 Z1479 29),Z5222,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2297 45),Z5721,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2979,(R (R Z7012 u70 70) u104 104),Z2979,Z2979⟩⟩,⟨⟨Z897,Z4247,Z897,Z897⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5336,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2497 49),(R Z6022 u68 68),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3095,(R Z7321 u28 28),Z3095,Z3095⟩⟩,⟨⟨Z1101,Z4430,Z1101,Z1101⟩,⟨(R Z1865 u104 104),Z5462,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2628,Z6546,Z2628,Z2628⟩,⟨Z3333,(R Z7607 u104 104),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3644,(R (R Z7802 u64 64) u104 104),(R u1 Z89 1)⟩,⟨Z1358,Z4675,Z1358,Z1358⟩,⟨Z2189,Z5619,Z2189,Z2189⟩,⟨(R u127 Z2828 127),(R (R Z6833 u28 28) u68 68),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z555,Z3857,Z555,Z555⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5244,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2321 109),Z5758,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3007,(R (R Z7094 u64 64) u71 71),Z3007,Z3007⟩⟩,⟨⟨Z942,Z4302,Z942,Z942⟩,⟨(R u106 Z1753 106),Z5370,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2516 113),(R Z6191 u28 28),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3181 u64 64),Z7390,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z1165,Z4471,Z1165,Z1165⟩,⟨Z1940,Z5501,Z1940,Z1940⟩,⟨Z2671,Z6587,Z2671,Z2671⟩,⟨Z3436,(R Z7699 u28 28),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3691,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1400,Z4703,Z1400,Z1400⟩,⟨Z2230,Z5654,Z2230,Z2230⟩,⟨(R u88 Z2870 88),(R (R Z6857 u68 68) u104 104),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z3938,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u29 Z1555 29),Z5268,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z5807,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨(R u127 Z3038 127),(R (R Z7147 u71 71) u104 104),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z986,Z4350,Z986,Z986⟩,⟨(R Z1814 u103 103),Z5410,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2549 113),Z6366,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R u127 Z3245 127),Z7525,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),Z4515,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R u39 Z1987 39),Z5528,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u113 Z2714 113),Z6643,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3489,(R (R Z7717 u28 28) u64 64),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,(R Z7743 u104 104),(R u65 Z21 65)⟩,⟨(R u93 Z1292 93),Z4547,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2056 u8 8),Z5557,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2762,(R (R Z6739 u68 68) u71 71),Z2762,Z2762⟩⟩,⟨⟨(R u1 Z408 1),Z3761,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1462 u76 76),Z5206,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R Z2263 u42 42),Z5700,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z2957,(R Z6962 u70 70),Z2957,Z2957⟩⟩,⟨⟨Z830,Z4220,Z830,Z830⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z5310,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z5974 u68 68),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3082,(R (R Z7247 u28 28) u64 64),Z3082,Z3082⟩⟩,⟨⟨(R u29 Z1044 29),Z4404,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1835,Z5443,Z1835,Z1835⟩,⟨(R u49 Z2591 49),(R Z6506 u28 28),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3304,(R Z7565 u64 64),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3616,Z7777,(R u1 Z39 1)⟩,⟨Z1345,Z4599,Z1345,Z1345⟩,⟨(R u106 Z2176 106),Z5598,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2784,(R Z6801 u68 68),Z2784,Z2784⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3827,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1486 93),Z5229,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2302 45),Z5739,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2985,(R (R Z7030 u64 64) u70 70),Z2985,Z2985⟩⟩,⟨⟨Z908,Z4258,Z908,Z908⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5343,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2504 49),(R Z6114 u71 71),(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3099,(R (R Z7352 u28 28) u64 64),Z3099,Z3099⟩⟩,⟨⟨(R Z1117 u24 24),Z4446,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R (R Z1869 u68 68) u104 104),Z5469,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨Z2646,Z6559,Z2646,Z2646⟩,⟨Z3341,Z7618,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3653,(R Z7808 u104 104),(R u1 Z99 1)⟩,⟨Z1380,Z4680,Z1380,Z1380⟩,⟨Z2203,Z5623,Z2203,Z2203⟩,⟨Z2841,(R Z6839 u68 68),Z2841,Z2841⟩⟩,⟨⟨(R Z559 u76 76),Z3864,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1507 29),Z5249,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z5776,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨(R Z3021 u63 63),(R (R (R Z7120 u28 28) u71 71) u104 104),(R Z3021 u63 63),(R Z3021 u63 63)⟩⟩,⟨⟨Z954,Z4322,Z954,Z954⟩,⟨Z1765,Z5378,Z1765,Z1765⟩,⟨(R u113 Z2521 113),(R Z6250 u28 28),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3196,Z7494,Z3196,Z3196⟩⟩,⟨⟨(R Z1171 u24 24),Z4492,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1948,Z5509,Z1948,Z1948⟩,⟨Z2675,(R Z6599 u64 64),Z2675,Z2675⟩,⟨Z3452,(R (R Z7705 u28 28) u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3718,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1407,Z4714,Z1407,Z1407⟩,⟨Z2237,Z5660,Z2237,Z2237⟩,⟨Z2877,(R Z6863 u68 68),Z2877,Z2877⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4195,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1567 29),Z5274,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z5812,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨(R u127 Z3044 127),(R (R Z7157 u64 64) u71 71),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z993,Z4356,Z993,Z993⟩,⟨Z1819,Z5418,Z1819,Z1819⟩,⟨(R u113 Z2553 113),Z6382,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R u127 (R Z3260 u125 125) 127),(R Z7538 u64 64),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨(R u88 (R u72 Z1239 72) 88),Z4519,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R u39 Z1998 39),Z5533,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2734,Z6658,Z2734,Z2734⟩,⟨Z3498,(R Z7721 u28 28),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3574,(R (R Z7747 u64 64) u104 104),(R u65 Z25 65)⟩,⟨Z1316,Z4568,Z1316,Z1316⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5575,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2770,(R (R Z6743 u68 68) u71 71),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z434 65),Z3765,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1468 29),Z5211,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2273,Z5708,Z2273,Z2273⟩,⟨(R Z2969 u42 42),(R (R (R Z6991 u28 28) u64 64) u70 70),(R Z2969 u42 42),(R Z2969 u42 42)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4236,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1645,Z5321,Z1645,Z1645⟩,⟨(R u80 Z2474 80),(R Z5994 u68 68),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3086,(R Z7277 u64 64),Z3086,Z3086⟩⟩,⟨⟨(R u93 Z1070 93),Z4414,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1839,Z5451,Z1839,Z1839⟩,⟨(R u113 Z2605 113),(R Z6522 u28 28),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3317,(R Z7581 u28 28),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3620,Z7783,(R u1 Z43 1)⟩,⟨Z1349,Z4604,Z1349,Z1349⟩,⟨(R u106 Z2180 106),Z5604,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2791,(R (R Z6810 u68 68) u104 104),Z2791,Z2791⟩⟩,⟨⟨(R u12 Z518 12),Z3843,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1491 93),Z5233,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2307 45),Z5744,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u106 Z2989 106),(R Z7059 u71 71),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z926,Z4276,Z926,Z926⟩,⟨Z1712,Z5352,Z1712,Z1712⟩,⟨(R u113 Z2508 113),(R Z6146 u71 71),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3103,(R Z7370 u104 104),Z3103,Z3103⟩⟩,⟨⟨(R u88 Z1122 88),Z4451,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u109 Z1905 109),Z5478,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2652,(R Z6570 u104 104),Z2652,Z2652⟩,⟨Z3357,(R Z7629 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3672,(R Z7826 u64 64),(R u1 Z103 1)⟩,⟨(R Z1385 u28 28),Z4687,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2212,Z5641,Z2212,Z2212⟩,⟨(R Z2861 u64 64),(R Z6844 u68 68),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z563 u76 76),Z3874,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1527 93),Z5256,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5781,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3028,(R (R (R Z7127 u28 28) u64 64) u71 71),Z3028,Z3028⟩⟩,⟨⟨Z960,Z4328,Z960,Z960⟩,⟨(R u39 Z1783 39),Z5385,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2525 49),Z6270,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3205 u125 125),(R (R Z7514 u28 28) u104 104),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨(R u88 Z1178 88),Z4496,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R Z1971 u104 104),Z5515,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2679,(R Z6610 u104 104),Z2679,Z2679⟩,⟨Z3458,(R (R Z7709 u28 28) u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u14 Z264 14),Z3724,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1411,Z4723,Z1411,Z1411⟩,⟨Z2241,Z5668,Z2241,Z2241⟩,⟨(R Z2887 u104 104),(R (R Z6873 u64 64) u68 68),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4202,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1590 93),Z5281,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z5855,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3054,(R Z7177 u28 28),Z3054,Z3054⟩⟩,⟨⟨(R (R Z1015 u24 24) u28 28),Z4369,(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1823,Z5425,Z1823,Z1823⟩,⟨(R u113 Z2557 113),(R Z6398 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R u127 Z3292 127),(R Z7542 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u88 (R u72 Z1244 72) 88),Z4532,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R u39 Z2002 39),Z5539,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨Z2742,(R Z6686 u64 64),Z2742,Z2742⟩,⟨Z3512,(R (R Z7726 u28 28) u64 64),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3589,(R Z7758 u64 64),(R u65 Z30 65)⟩,⟨(R Z1329 u28 28),Z4574,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u109 Z2122 109),Z5581,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2775,(R (R Z6763 u64 64) u68 68),Z2775,Z2775⟩⟩,⟨⟨Z459,Z3794,Z459,Z459⟩,⟨(R u29 Z1473 29),Z5217,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u106 Z2280 106),Z5714,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z2973,(R (R Z7001 u70 70) u104 104),Z2973,Z2973⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4240,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u88 Z1650 88),Z5325,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2490 49),(R Z6006 u68 68),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3090,(R Z7286 u64 64),Z3090,Z3090⟩⟩,⟨⟨(R u93 Z1083 93),Z4425,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1846,Z5458,Z1846,Z1846⟩,⟨(R u113 Z2615 113),Z6535,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3323,(R Z7589 u104 104),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3637,(R Z7790 u64 64),(R u65 Z70 65)⟩,⟨Z1354,Z4614,Z1354,Z1354⟩,⟨(R u106 Z2185 106),Z5611,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u39 Z2806 39),(R (R Z6829 u28 28) u68 68),(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨Z531,Z3850,Z531,Z531⟩,⟨(R (R u93 Z1499 93) u125 125),Z5238,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2315 109),Z5750,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2994,(R Z7088 u71 71),Z2994,Z2994⟩⟩,⟨⟨Z933,Z4294,Z933,Z933⟩,⟨(R u106 Z1749 106),Z5364,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2512 113),Z6170,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7376 u64 64) u104 104),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u88 Z1136 88),Z4462,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1924,Z5496,Z1924,Z1924⟩,⟨Z2664,Z6578,Z2664,Z2664⟩,⟨Z3378,(R Z7692 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3680,Z7844,(R u65 Z130 65)⟩,⟨Z1392,Z4696,Z1392,Z1392⟩,⟨Z2218,Z5647,Z2218,Z2218⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6850 u68 68),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u12 Z574 12),Z3878,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1535 93),Z5263,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z5802,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R u127 Z3032 127),(R Z7139 u71 71),(R u127 Z3032 127),(R u127 Z3032 127)⟩⟩,⟨⟨Z982,Z4345,Z982,Z982⟩,⟨Z1801,Z5404,Z1801,Z1801⟩,⟨(R u49 Z2529 49),Z6286,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3209 u125 125),(R Z7518 u28 28),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R Z1200 u71 71),Z4503,(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨(R Z1975 u70 70),Z5519,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R u49 Z2688 49),Z6631,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3464,(R Z7713 u28 28),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z314,Z3737,Z314,Z314⟩,⟨Z1443,Z5195,Z1443,Z1443⟩,⟨(R u12 Z2249 12),Z5676,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u113 Z2921 113),(R (R Z6880 u64 64) u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4211,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5299,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u109 Z2421 109),Z5863,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3073 u64 64),(R Z7207 u104 104),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u88 Z1022 88),Z4380,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1827,Z5429,Z1827,Z1827⟩,⟨(R u49 Z2576 49),Z6422,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R u127 Z3296 127),Z7546,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z1254,Z4536,Z1254,Z1254⟩,⟨(R u39 Z2033 39),Z5546,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2748,(R Z6707 u64 64),Z2748,Z2748⟩,⟨Z3531,(R Z7733 u104 104),Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3560,(R Z7740 u64 64),(R u1 Z18 1)⟩,⟨(R u93 Z1281 93),Z4543,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2042,Z5554,Z2042,Z2042⟩,⟨Z2754,(R (R Z6734 u68 68) u71 71),Z2754,Z2754⟩⟩,⟨⟨(R u39 Z319 39),Z3758,(R u39 Z319 39),(R u39 Z319 39)⟩,⟨Z1454,Z5203,Z1454,Z1454⟩,⟨(R u12 Z2260 12),Z5695,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2946,(R (R Z6951 u70 70) u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4217,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5305,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z5958 u68 68) u71 71),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3079,(R (R Z7240 u28 28) u104 104),Z3079,Z3079⟩⟩,⟨⟨(R u88 Z1033 88),Z4399,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1832,Z5438,Z1832,Z1832⟩,⟨(R u49 Z2588 49),(R Z6494 u28 28),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3301,Z7559,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,(R Z7771 u104 104),(R u1 Z36 1)⟩,⟨Z1341,Z4582,Z1341,Z1341⟩,⟨(R u106 Z2171 106),Z5593,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2781,(R (R Z6798 u68 68) u104 104),Z2781,Z2781⟩⟩,⟨⟨(R u14 Z476 14),Z3813,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5224,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2298 45),Z5722,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u106 Z2982 106),(R (R (R Z7015 u64 64) u70 70) u104 104),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z904,Z4248,Z904,Z904⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5337,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2499 49),(R (R Z6026 u64 64) u68 68),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3096,(R (R Z7345 u28 28) u104 104),Z3096,Z3096⟩⟩,⟨⟨Z1105,Z4434,Z1105,Z1105⟩,⟨(R (R Z1866 u68 68) u104 104),Z5464,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2633,Z6547,Z2633,Z2633⟩,⟨Z3335,(R (R Z7611 u64 64) u104 104),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3647,(R Z7803 u104 104),(R u1 Z90 1)⟩,⟨Z1359,Z4676,Z1359,Z1359⟩,⟨Z2197,Z5620,Z2197,Z2197⟩,⟨(R u127 Z2831 127),(R (R Z6834 u28 28) u68 68),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z556,Z3859,Z556,Z556⟩,⟨(R u29 Z1504 29),Z5245,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2322 109),Z5759,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3009,(R Z7101 u71 71),Z3009,Z3009⟩⟩,⟨⟨Z943,Z4306,Z943,Z943⟩,⟨(R u106 Z1755 106),Z5371,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2517 113),Z6206,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3182 u64 64),(R Z7490 u28 28),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z1167,Z4478,Z1167,Z1167⟩,⟨Z1943,Z5503,Z1943,Z1943⟩,⟨Z2672,Z6591,Z2672,Z2672⟩,⟨Z3437,(R Z7700 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3697,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1402,Z4704,Z1402,Z1402⟩,⟨Z2231,Z5657,Z2231,Z2231⟩,⟨Z2871,(R (R Z6858 u68 68) u104 104),Z2871,Z2871⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4190,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u29 Z1556 29),Z5271,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2363 109),Z5808,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3041,(R (R (R Z7151 u64 64) u71 71) u104 104),Z3041,Z3041⟩⟩,⟨⟨Z988,Z4351,Z988,Z988⟩,⟨Z1815,Z5412,Z1815,Z1815⟩,⟨(R u113 Z2550 113),(R Z6370 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R u127 Z3246 127),(R Z7531 u104 104),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R u88 (R u72 Z1235 72) 88),Z4516,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R u39 Z1990 39),Z5529,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u113 Z2719 113),Z6647,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3491,(R Z7718 u28 28),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3568,(R Z7744 u104 104),(R u65 Z22 65)⟩,⟨(R u93 Z1293 93),Z4548,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2083,Z5572,Z2083,Z2083⟩,⟨Z2763,(R (R (R Z6740 u68 68) u71 71) u104 104),Z2763,Z2763⟩⟩,⟨⟨(R u1 Z414 1),Z3762,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1463 u76 76),Z5208,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u106 Z2269 106),Z5702,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z2959,(R (R Z6963 u70 70) u104 104),Z2959,Z2959⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4231,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u88 Z1637 88),Z5316,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u80 Z2468 80),(R Z5978 u68 68),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3083,(R Z7265 u104 104),Z3083,Z3083⟩⟩,⟨⟨(R u29 Z1056 29),Z4406,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1836,Z5445,Z1836,Z1836⟩,⟨(R u113 Z2602 113),(R Z6510 u28 28),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3305,(R Z7578 u28 28),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3617,Z7778,(R u1 Z40 1)⟩,⟨Z1346,Z4600,Z1346,Z1346⟩,⟨(R u106 Z2177 106),Z5599,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2785,(R (R Z6805 u64 64) u68 68),Z2785,Z2785⟩⟩,⟨⟨Z512,Z3829,Z512,Z512⟩,⟨(R u93 Z1487 93),Z5230,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2303 45),Z5740,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u106 Z2986 106),(R (R Z7035 u64 64) u70 70),(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨Z920,Z4270,Z920,Z920⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5346,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2505 49),(R (R Z6126 u28 28) u71 71),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3100,(R Z7354 u104 104),Z3100,Z3100⟩⟩,⟨⟨(R Z1118 u24 24),Z4447,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R (R Z1870 u68 68) u104 104),Z5471,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨Z2647,Z6563,Z2647,Z2647⟩,⟨Z3351,(R Z7622 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3654,(R Z7810 u104 104),(R u1 Z100 1)⟩,⟨(R Z1381 u28 28),Z4682,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2209,Z5638,Z2209,Z2209⟩,⟨Z2843,(R (R Z6840 u68 68) u104 104),Z2843,Z2843⟩⟩,⟨⟨(R Z560 u76 76),Z3866,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5253,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨Z2329,Z5777,Z2329,Z2329⟩,⟨Z3023,(R (R Z7121 u28 28) u71 71),Z3023,Z3023⟩⟩,⟨⟨Z955,Z4323,Z955,Z955⟩,⟨(R u39 Z1770 39),Z5379,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2522,Z6254,Z2522,Z2522⟩,⟨Z3198,Z7496,Z3198,Z3198⟩⟩,⟨⟨(R Z1172 u24 24),Z4493,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1949,Z5510,Z1949,Z1949⟩,⟨Z2676,(R Z6602 u104 104),Z2676,Z2676⟩,⟨Z3454,(R (R Z7706 u28 28) u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),Z3719,(R (R Z244 u70 70) u71 71),(R (R Z244 u70 70) u71 71)⟩,⟨Z1408,Z4715,Z1408,Z1408⟩,⟨Z2238,Z5661,Z2238,Z2238⟩,⟨(R u88 Z2879 88),(R (R Z6868 u64 64) u68 68),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u14 Z689 14),Z4196,(R u14 Z689 14),(R u14 Z689 14)⟩,⟨(R u93 Z1580 93),Z5275,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2386 45),Z5814,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3045,(R Z7159 u71 71),Z3045,Z3045⟩⟩,⟨⟨Z999,Z4360,Z999,Z999⟩,⟨Z1820,Z5419,Z1820,Z1820⟩,⟨(R u113 Z2554 113),Z6386,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7539 u104 104),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R u88 Z1240 88),Z4520,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u39 Z1999 39),Z5536,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2736,(R Z6670 u64 64),Z2736,Z2736⟩,⟨Z3500,(R (R Z7722 u28 28) u64 64),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3575,Z7748,(R u65 Z26 65)⟩,⟨Z1317,Z4569,Z1317,Z1317⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5577,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2771,(R (R Z6744 u68 68) u71 71),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z446 65),Z3767,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1469 29),Z5212,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2274,Z5711,Z2274,Z2274⟩,⟨(R Z2970 u42 42),(R Z6994 u70 70),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4237,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u88 (R u80 Z1646 80) 88),Z5322,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u80 Z2477 80),(R Z5995 u68 68),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3087,(R Z7282 u64 64),Z3087,Z3087⟩⟩,⟨⟨(R u93 Z1076 93),Z4415,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1840,Z5452,Z1840,Z1840⟩,⟨(R u113 Z2612 113),(R Z6526 u28 28),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3318,(R Z7582 u28 28),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3632,Z7784,(R u1 Z44 1)⟩,⟨Z1350,Z4606,Z1350,Z1350⟩,⟨(R u106 Z2182 106),Z5605,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2794,(R Z6811 u68 68),Z2794,Z2794⟩⟩,⟨⟨(R u12 Z519 12),Z3845,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1493 93),Z5235,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5745,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z2990,(R Z7082 u71 71),Z2990,Z2990⟩⟩,⟨⟨Z930,Z4278,Z930,Z930⟩,⟨Z1735,Z5358,Z1735,Z1735⟩,⟨(R u113 Z2509 113),(R Z6150 u71 71),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3104,(R Z7371 u104 104),Z3104,Z3104⟩⟩,⟨⟨(R u88 Z1125 88),Z4452,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u109 Z1906 109),Z5479,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2653,(R Z6571 u104 104),Z2653,Z2653⟩,⟨Z3359,(R Z7688 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3675,Z7835,(R u1 Z104 1)⟩,⟨Z1388,Z4693,Z1388,Z1388⟩,⟨Z2213,Z5643,Z2213,Z2213⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z6847 u64 64) u68 68),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z564,Z3875,Z564,Z564⟩,⟨(R u93 Z1530 93),Z5258,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2337 45),Z5783,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3029,(R (R Z7129 u71 71) u104 104),Z3029,Z3029⟩⟩,⟨⟨Z962,Z4329,Z962,Z962⟩,⟨Z1789,Z5386,Z1789,Z1789⟩,⟨(R u49 Z2526 49),Z6274,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3206 u125 125),(R Z7515 u28 28),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨(R u88 Z1179 88),Z4498,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R (R Z1972 u70 70) u104 104),Z5516,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z2680,(R (R Z6626 u64 64) u104 104),Z2680,Z2680⟩,⟨Z3460,(R (R Z7710 u28 28) u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u14 Z265 14),Z3726,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1412,Z4724,Z1412,Z1412⟩,⟨Z2242,Z5670,Z2242,Z2242⟩,⟨Z2893,(R Z6874 u68 68),Z2893,Z2893⟩⟩,⟨⟨Z724,Z4203,Z724,Z724⟩,⟨(R u93 Z1591 93),Z5282,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2409 109),Z5857,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3055,(R Z7180 u104 104),Z3055,Z3055⟩⟩,⟨⟨(R u88 Z1016 88),Z4370,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1824,Z5426,Z1824,Z1824⟩,⟨(R u113 Z2558 113),(R Z6406 u28 28),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R u127 Z3293 127),(R Z7543 u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u88 (R u72 Z1246 72) 88),Z4533,(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨(R u39 Z2003 39),Z5540,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨Z2743,Z6690,Z2743,Z2743⟩,⟨Z3517,(R (R Z7729 u28 28) u64 64),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3591,Z7761,(R u65 Z31 65)⟩,⟨(R Z1330 u28 28),Z4576,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u106 Z2164 106),Z5582,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2777,(R (R Z6768 u28 28) u68 68),Z2777,Z2777⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z3799,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u29 Z1474 29),Z5218,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u106 Z2282 106),Z5715,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u106 Z2975 106),(R Z7003 u70 70),(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨Z883,Z4242,Z883,Z883⟩,⟨(R u80 Z1651 80),Z5329,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2492 49),(R Z6010 u68 68),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3091,(R Z7309 u28 28),Z3091,Z3091⟩⟩,⟨⟨(R u93 Z1088 93),Z4426,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1847,Z5459,Z1847,Z1847⟩,⟨(R u113 Z2616 113),(R Z6538 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3325,Z7599,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3639,(R Z7797 u104 104),(R u65 Z71 65)⟩,⟨Z1355,Z4615,Z1355,Z1355⟩,⟨(R u106 Z2186 106),Z5612,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u127 Z2815 127),(R (R Z6830 u28 28) u68 68),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨Z550,Z3854,Z550,Z550⟩,⟨Z1500,Z5241,Z1500,Z1500⟩,⟨(R u109 Z2317 109),Z5755,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2999,(R Z7089 u71 71),Z2999,Z2999⟩⟩,⟨⟨Z934,Z4295,Z934,Z934⟩,⟨Z1750,Z5367,Z1750,Z1750⟩,⟨(R u113 Z2513 113),Z6178,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3158,Z7377,Z3158,Z3158⟩⟩,⟨⟨(R Z1146 u70 70),Z4463,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1934,Z5497,Z1934,Z1934⟩,⟨Z2665,Z6579,Z2665,Z2665⟩,⟨Z3432,(R (R Z7696 u28 28) u64 64),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z3682,Z7846,(R (R Z139 u68 68) u71 71)⟩,⟨Z1394,Z4699,Z1394,Z1394⟩,⟨Z2223,Z5648,Z2223,Z2223⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6852 u68 68),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u12 Z580 12),Z3879,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R Z1552 u78 78),Z5264,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 Z2357 109),Z5803,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3033,(R (R Z7144 u64 64) u71 71),Z3033,Z3033⟩⟩,⟨⟨Z983,Z4346,Z983,Z983⟩,⟨Z1811,Z5405,Z1811,Z1811⟩,⟨(R u49 Z2530 49),Z6350,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u127 Z3242 127),(R (R Z7521 u28 28) u64 64),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨(R u88 Z1228 88),Z4506,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R Z1976 u70 70) u104 104),Z5521,(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨Z2705,Z6634,Z2705,Z2705⟩,⟨Z3465,(R Z7714 u28 28),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u39 Z315 39),Z3738,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1446,Z5197,Z1446,Z1446⟩,⟨Z2250,Z5677,Z2250,Z2250⟩,⟨(R u113 Z2928 113),(R (R (R Z6893 u70 70) u71 71) u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4212,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5300,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z5864,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,⟨(R (R Z3074 u28 28) u64 64),Z7211,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z1024,Z4381,Z1024,Z1024⟩,⟨Z1828,Z5432,Z1828,Z1828⟩,⟨(R u49 Z2577 49),Z6426,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R u127 Z3297 127),(R Z7551 u64 64),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u29 Z1255 29),Z4538,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z2035 39),Z5547,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2749,(R (R Z6717 u68 68) u70 70),Z2749,Z2749⟩,⟨Z3536,Z7734,Z3536,Z3536⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34871 ok34871)
