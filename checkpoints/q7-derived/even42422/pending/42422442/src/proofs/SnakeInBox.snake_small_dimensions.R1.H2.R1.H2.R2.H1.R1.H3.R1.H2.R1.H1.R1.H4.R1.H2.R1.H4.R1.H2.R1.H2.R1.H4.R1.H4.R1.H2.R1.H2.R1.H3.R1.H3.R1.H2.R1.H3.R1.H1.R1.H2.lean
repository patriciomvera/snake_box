import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s38101 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1117028513516011702) (lf 8781695092272004923406) (lf 57349)) (node (lf 15637815463) (lf 819744752982736926) (lf 15637815463) (lf 15637815463)) (node (lf 12819226783) (lf 136350046027806) (lf 12819226783) (lf 12819226783)) (node (lf 1810645) (lf 1130500273023090702) (lf 1810645) (lf 1810645))) (node (node (lf 1140924421) (lf 3211529) (lf 8560226081394077073430) (lf 1140924421)) (node (lf 61026184060967) (lf 1008911876090257472) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535120453641) (lf 9150548926545760272430) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986815079) (lf 13154345028) (lf 7986815079) (lf 7986815079))) (node (node (lf 10035389073414974177288) (lf 3424567) (lf 8560172052492199690288) (lf 10035389073414974177288)) (node (lf 64324987412517) (lf 1135039058432458864) (lf 64324987412517) (lf 64324987412517)) (node (lf 61028331806735) (lf 109964048269376) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507057873069) (lf 7674638242969750470664) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1810573) (lf 3195235) (lf 130857722298476) (lf 1810573)) (node (lf 8120639541) (lf 1080981565829988368) (lf 8120639541) (lf 8120639541)) (node (lf 134705007206597) (lf 15033172046) (lf 134705007206597) (lf 134705007206597)) (node (lf 1085498367919587504) (lf 8707800028486463782924) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 1335443) (lf 136905775554745) (lf 8707691946493453205524) (lf 1335443)) (node (lf 1044931881714614408) (lf 878307491996762156) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 680003) (lf 8265006130714777223212) (lf 680003) (lf 680003)) (node (lf 6510321745) (lf 1130534358286712852) (lf 6510321745) (lf 6510321745))) (node (node (lf 909820592747806859) (lf 3358995) (lf 7231916400593078714404) (lf 909820592747806859)) (node (lf 131404458746023) (lf 13422362659) (lf 131404458746023) (lf 131404458746023)) (node (lf 128106595131529) (lf 7822284277342989189172) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781959) (lf 1130534362313244752) (lf 16577781959) (lf 16577781959))) (node (node (lf 5704425491) (lf 3547567) (lf 8560172056890246201400) (lf 5704425491)) (node (lf 134702591025317) (lf 900806791724777488) (lf 134702591025317) (lf 134702591025317)) (node (lf 53331750412305) (lf 117660629778496) (lf 53331750412305) (lf 53331750412305)) (node (lf 8855504637150434525356) (lf 108860778528776) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 15101075615) (lf 3506547) (lf 15101075615) (lf 15101075615)) (node (lf 1007677) (lf 7379481342685233922078) (lf 1007677) (lf 1007677)) (node (lf 12618104422856248573974) (lf 123159664394326) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 66528306159701) (lf 6789077437138304417806) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 11074084997) (lf 2072701) (lf 9076897043945958047764) (lf 11074084997)) (node (lf 26941055131685) (lf 1008901984982138926) (lf 26941055131685) (lf 26941055131685)) (node (lf 117111478853765) (lf 123156845821996) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990887) (lf 1130500274633703462) (lf 1990887) (lf 1990887))) (node (node (lf 13758734477) (lf 3227941) (lf 8707755005684329529380) (lf 13758734477)) (node (lf 62126769446957) (lf 116553870327875) (lf 62126769446957) (lf 62126769446957)) (node (lf 1679437) (lf 9150593965840568942644) (lf 1679437) (lf 1679437)) (node (lf 15638257865) (lf 5239505895649074839560) (lf 15638257865) (lf 15638257865))) (node (node (lf 5838921751) (lf 3539277) (lf 108864805060676) (lf 5838921751)) (node (lf 65424633159703) (lf 1116988373152940048) (lf 65424633159703) (lf 65424633159703)) (node (lf 132506252353741) (lf 1135017065582280776) (lf 132506252353741) (lf 132506252353741)) (node (lf 131957436235950) (lf 6493893502061884063756) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 15369347237) (lf 3244417) (lf 15369347237) (lf 15369347237)) (node (lf 2056371) (lf 7527136360068471586846) (lf 2056371) (lf 2056371)) (node (lf 761931) (lf 137999849668635) (lf 761931) (lf 761931)) (node (lf 139104664576181) (lf 7305658328797149446158) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 4764917767) (lf 8121098305) (lf 8707655918795945803798) (lf 4764917767)) (node (lf 130304007577765) (lf 13087703092) (lf 130304007577765) (lf 130304007577765)) (node (lf 98531217821732469624815622) (lf 864786791201767470) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564549) (lf 1130517867491098672) (lf 7852564549) (lf 7852564549))) (node (node (lf 783713206178758790) (lf 3408175) (lf 108862791794726) (lf 783713206178758790)) (node (lf 16174817457) (lf 14227767363) (lf 16174817457) (lf 16174817457)) (node (lf 130305886871693) (lf 1008906378532208694) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943819) (lf 7231790284410349322248) (lf 16040943819) (lf 16040943819))) (node (node (lf 1543675913) (lf 3473751) (lf 129755660517446) (lf 1543675913)) (node (lf 135802505322663) (lf 109956397858832) (lf 135802505322663) (lf 135802505322663)) (node (lf 16309215443) (lf 9298113888429124780108) (lf 16309215443) (lf 16309215443)) (node (lf 7584194609) (lf 7305649320498383061004) (lf 7584194609) (lf 7584194609))) (node (node (lf 12282355879) (lf 13086867472) (lf 12282355879) (lf 12282355879)) (node (lf 16980091061) (lf 1080950779504345118) (lf 16980091061) (lf 16980091061)) (node (lf 1728715) (lf 1130494775330652172) (lf 1728715) (lf 1728715)) (node (lf 2023543) (lf 9002839848374808018958) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1106053) (lf 2039929) (lf 82473304375316) (lf 1106053)) (node (lf 12416589989) (lf 86866653634590) (lf 12416589989) (lf 12416589989)) (node (lf 4362592305) (lf 7895990184446622285868) (lf 4362592305) (lf 4362592305)) (node (lf 1826911) (lf 1130512367651176462) (lf 1826911) (lf 1826911))) (node (node (lf 13490004103) (lf 3391755) (lf 129752439291926) (lf 13490004103)) (node (lf 91276186993368266130636814) (lf 1135012670153392192) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 57729259970569) (lf 123156980039726) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927751) (lf 1130534361507938372) (lf 7449927751) (lf 7449927751))) (node (node (lf 1204243) (lf 3391803) (lf 8560181059691454447664) (lf 1204243)) (node (lf 93089501971846011145191444) (lf 1135043456478969976) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 100949364581849158054887438) (lf 9150503900445091135552) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 139104396091621) (lf 9002803816279254106120) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10551960965571011592206) (lf 3211625) (lf 135256305746036) (lf 10551960965571011592206)) (node (lf 136901614297269) (lf 16107044880) (lf 136901614297269) (lf 136901614297269)) (node (lf 1098999269653364932) (lf 16643981390) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1085497268139327664) (lf 135249326424076) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 872488965) (lf 1121531563521933496) (lf 107762072190996) (lf 872488965)) (node (lf 1400875) (lf 1080958479508570156) (lf 1400875) (lf 1400875)) (node (lf 1728707) (lf 8855337969871575646252) (lf 1728707) (lf 1728707)) (node (lf 123709958095056) (lf 1130500273559961622) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 24740152582149) (lf 3424537) (lf 8781442902787499622436) (lf 24740152582149)) (node (lf 8781442908838841073806) (lf 112161125417036) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8560226109437932765320) (lf 9298023803242437673012) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1908841) (lf 16846258284) (lf 1908841) (lf 1908841))) (node (node (lf 117110136283283) (lf 3293509) (lf 114361557975096) (lf 117110136283283)) (node (lf 6936804533563976614036) (lf 10603446288) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 62128917192781) (lf 123158187999296) (lf 62128917192781) (lf 62128917192781)) (node (lf 1957999) (lf 8781587002582412951560) (lf 1957999) (lf 1957999))) (node (node (lf 319523) (lf 3277175) (lf 319523) (lf 319523)) (node (lf 417835) (lf 9150368773764572102686) (lf 417835) (lf 417835)) (node (lf 135804653068487) (lf 9150666047623862812768) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727597867093) (lf 8559964868217642598414) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 11074183301) (lf 1139548161054703836) (lf 7305649325995941199894) (lf 11074183301)) (node (lf 59926672416805) (lf 11678277678) (lf 59926672416805) (lf 59926672416805)) (node (lf 125908377182341) (lf 136350985551916) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925315) (lf 1130517866820010022) (lf 1925315) (lf 1925315))) (node (node (lf 25839664226315) (lf 3162407) (lf 129753378816036) (lf 25839664226315)) (node (lf 11216124826914795126800) (lf 136352529055822) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 59928551661581) (lf 136351522422836) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835899593) (lf 7674476113383164837896) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 118208171532435) (lf 3539279) (lf 127556503011396) (lf 118208171532435)) (node (lf 101717107957927) (lf 12080021520) (lf 101717107957927) (lf 101717107957927)) (node (lf 131956429430988) (lf 117661166649416) (lf 131956429430988) (lf 131956429430988)) (node (lf 7584211053) (lf 9002650696090946486284) (lf 7584211053) (lf 7584211053))) (node (node (lf 99517413499013) (lf 107212987154448) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362575917) (lf 105563719991326) (lf 4362575917) (lf 4362575917)) (node (lf 1007711) (lf 1130485978969063432) (lf 1007711) (lf 1007711)) (node (lf 136905641205973) (lf 7231916388498450808846) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 11208302727) (lf 3162371) (lf 7305739397988488773654) (lf 11208302727)) (node (lf 130303739076749) (lf 100066497511478) (lf 130303739076749) (lf 130303739076749)) (node (lf 127007083520135) (lf 9298023799943902789678) (lf 127007083520135) (lf 127007083520135)) (node (lf 16443580645) (lf 1130534360165761072) (lf 16443580645) (lf 16443580645))) (node (node (lf 95668115988614) (lf 3178801) (lf 129753513033766) (lf 95668115988614)) (node (lf 3557187603) (lf 1117015860944044067) (lf 3557187603) (lf 3557187603)) (node (lf 130306960662733) (lf 8265105215404137693238) (lf 130306960662733) (lf 130306960662733)) (node (lf 68726792478797) (lf 8707529810309797806088) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1261038683465875464) (lf 3440987) (lf 127557308317776) (lf 1261038683465875464)) (node (lf 9076653869361651925158) (lf 1135017065582231568) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1744981) (lf 8855446073854818779212) (lf 1744981) (lf 1744981)) (node (lf 62129454063665) (lf 6789194529629104635916) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 15503646887) (lf 123156241842192) (lf 15503646887) (lf 15503646887)) (node (lf 1564735) (lf 9298113863140357341214) (lf 1564735) (lf 1564735)) (node (lf 6510321749) (lf 1130504670935449612) (lf 6510321749) (lf 6510321749)) (node (lf 13798705064518622167094) (lf 7674737325460087685134) (lf 13798705064518622167094) (lf 13798705064518622167094))))) (node (node (node (node (lf 1597573) (lf 8121147497) (lf 6125057704176870785044) (lf 1597573)) (node (lf 15637880997) (lf 1116982328389730334) (lf 15637880997) (lf 15637880997)) (node (lf 12953575601) (lf 7084360466799689891884) (lf 12953575601) (lf 12953575601)) (node (lf 6376054863) (lf 1130537656418992142) (lf 6376054863) (lf 6376054863))) (node (node (lf 1006739467) (lf 3211535) (lf 8707908120375079010326) (lf 1006739467)) (node (lf 131403519221931) (lf 13087801408) (lf 131403519221931) (lf 131403519221931)) (node (lf 114912455614661) (lf 9298276001523035996206) (lf 114912455614661) (lf 114912455614661)) (node (lf 6912794663) (lf 16845946950) (lf 6912794663) (lf 6912794663))) (node (node (lf 12013707411) (lf 3277117) (lf 8781587024572645507120) (lf 12013707411)) (node (lf 101716973740181) (lf 16644595832) (lf 101716973740181) (lf 101716973740181)) (node (lf 44535523156041) (lf 1080969471202017344) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104396091565) (lf 101164197019656) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10671546511) (lf 3342697) (lf 10671546511) (lf 10671546511)) (node (lf 12953526453) (lf 6641602572536254922782) (lf 12953526453) (lf 12953526453)) (node (lf 1098999269653250196) (lf 9150666041026793046100) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577896691) (lf 6124985643284297842702) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1409392645) (lf 136905574121656) (lf 114359142055956) (lf 1409392645)) (node (lf 11745468587) (lf 1135001675037114412) (lf 11745468587) (lf 11745468587)) (node (lf 46734412128261) (lf 1008900880974069804) (lf 46734412128261) (lf 46734412128261)) (node (lf 942187) (lf 1130517865746268182) (lf 942187) (lf 942187))) (node (node (lf 9887797105876965343236) (lf 3359007) (lf 101166076067876) (lf 9887797105876965343236)) (node (lf 1450033) (lf 1008918473160097859) (lf 1450033) (lf 1450033)) (node (lf 1663051) (lf 109963242962996) (lf 1663051) (lf 1663051)) (node (lf 13282196222757368004680) (lf 1130533264412213352) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 954862087049461892) (lf 3293511) (lf 127555697705016) (lf 954862087049461892)) (node (lf 9002857885867424645268) (lf 1008900880973791248) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53331750363153) (lf 9298276011418640646208) (lf 53331750363153) (lf 53331750363153)) (node (lf 61030076637231) (lf 130851011411976) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 1400995) (lf 3219847) (lf 1400995) (lf 1400995)) (node (lf 1564861) (lf 98966650126366) (lf 1564861) (lf 1564861)) (node (lf 1108007568553951430) (lf 136354475212896) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727329300533) (lf 6493992582353198022670) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 1006706695) (lf 9335178535360133824700) (lf 7305658333195195957270) (lf 1006706695)) (node (lf 90673421238059478307651620) (lf 864790095440904244) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8412670170696942895236) (lf 98967723868206) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8929278100447367282850) (lf 1130534359494672422) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 43433863667727) (lf 3309863) (lf 7674638259462424887334) (lf 43433863667727)) (node (lf 106114751783085) (lf 1597518) (lf 106114751783085) (lf 106114751783085)) (node (lf 100344827939109294114947084) (lf 105565330604086) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175145161) (lf 6124958618387998687240) (lf 16175145161) (lf 16175145161))) (node (node (lf 118209782210711) (lf 3391829) (lf 135253084520516) (lf 118209782210711)) (node (lf 105015777091735) (lf 12214255632) (lf 105015777091735) (lf 105015777091735)) (node (lf 5839167571) (lf 131954818023496) (lf 5839167571) (lf 5839167571)) (node (lf 62129856913457) (lf 6789077436038792790028) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1368103) (lf 105564055535632) (lf 1368103) (lf 1368103)) (node (lf 8389107757) (lf 8855337962174994251806) (lf 8389107757) (lf 8389107757)) (node (lf 104576584825608356753915930) (lf 1130512367248523272) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104664461493) (lf 8707655914397899292686) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 13355835527) (lf 3293443) (lf 8707691947592964833302) (lf 13355835527)) (node (lf 8707655931444491223180) (lf 1116999922186387510) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1035937878814244998) (lf 112161863598126) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906676933) (lf 1130512370469748792) (lf 15906676933) (lf 15906676933))) (node (node (lf 26939175854089) (lf 3375413) (lf 7305739412282139934768) (lf 26939175854089)) (node (lf 12148170899) (lf 1135030264486920288) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898132676) (lf 9298167919530025418806) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129722466349) (lf 82472499068936) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 153935386148872) (lf 3375457) (lf 135253889826896) (lf 153935386148872)) (node (lf 9076653868811560468630) (lf 1135019264605519888) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12544308438262509879364) (lf 131955086458956) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 132507192107185) (lf 7674674273965792755724) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 127005338427527) (lf 136350381572112) (lf 127005338427527) (lf 127005338427527)) (node (lf 4228309039) (lf 9150548917749667250206) (lf 4228309039) (lf 4228309039)) (node (lf 8389369941) (lf 16845471756) (lf 8389369941) (lf 8389369941)) (node (lf 136905775538359) (lf 8781587005880947834894) (lf 136905775538359) (lf 136905775538359))))) (node (node (node (node (lf 1597575) (lf 8121131065) (lf 96766955749396) (lf 1597575)) (node (lf 15637815433) (lf 10603749406) (lf 15637815433) (lf 15637815433)) (node (lf 1597507) (lf 8264961094718503436332) (lf 1597507) (lf 1597507)) (node (lf 15101321375) (lf 1130504671472320532) (lf 15101321375) (lf 15101321375))) (node (node (lf 13624254603) (lf 3440913) (lf 7231871364596804927524) (lf 13624254603)) (node (lf 131403519221903) (lf 1080973872671359048) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912455614601) (lf 8264961099116549947444) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257831) (lf 1130537660177088582) (lf 15638257831) (lf 15638257831))) (node (node (lf 14161436819) (lf 3440961) (lf 135251742343216) (lf 14161436819)) (node (lf 134702322573461) (lf 774706000279355408) (lf 134702322573461) (lf 134702322573461)) (node (lf 53331750412361) (lf 9150539929242110165056) (lf 53331750412361) (lf 53331750412361)) (node (lf 130307497500845) (lf 7674728314962298044424) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14966579343) (lf 3309933) (lf 14966579343) (lf 14966579343)) (node (lf 1116998273120780468) (lf 8264916051025648255006) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 12618104422856248672326) (lf 136353669906516) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577880243) (lf 81373390077966) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 4630683653) (lf 1007723) (lf 134150351650836) (lf 4630683653)) (node (lf 15772016811) (lf 864786796906020910) (lf 15772016811) (lf 15772016811)) (node (lf 117111747322053) (lf 9150548925446248644652) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990885) (lf 1130534358420930582) (lf 1990885) (lf 1990885))) (node (node (lf 112711552835723) (lf 3490079) (lf 8560172045895129923620) (lf 112711552835723)) (node (lf 35737416622097) (lf 13691543628) (lf 35737416622097) (lf 35737416622097)) (node (lf 15772262603) (lf 12080234548) (lf 15772262603) (lf 15772262603)) (node (lf 132506789404873) (lf 1130537662727225452) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5838659603) (lf 3391821) (lf 135252279214136) (lf 5838659603)) (node (lf 65424767508519) (lf 864786790262095888) (lf 65424767508519) (lf 65424767508519)) (node (lf 101553901283135817486237712) (lf 112163608428616) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507192058031) (lf 8781695088973470040072) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10773348923200854310916) (lf 3441021) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1564851) (lf 8264961087021922041886) (lf 1564851) (lf 1564851)) (node (lf 1108007568553853078) (lf 138554572243056) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139104933028083) (lf 8560027918612425900046) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 1543626759) (lf 8389533793) (lf 7305703369191469744150) (lf 1543626759)) (node (lf 97318390292621) (lf 1080971125033140276) (lf 97318390292621) (lf 97318390292621)) (node (lf 56630687899719) (lf 7896026214343152943150) (lf 56630687899719) (lf 56630687899719)) (node (lf 7047258181) (lf 828759096714264624) (lf 7047258181) (lf 7047258181))) (node (node (lf 81605370723245044590043142) (lf 3457325) (lf 101166210285606) (lf 81605370723245044590043142)) (node (lf 132504104607919) (lf 1080980471888609364) (lf 132504104607919) (lf 132504104607919)) (node (lf 130306155323595) (lf 8265060179407863906358) (lf 130306155323595) (lf 130306155323595)) (node (lf 109412288176133265261412394) (lf 7674485120582419595272) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 963870386419851410) (lf 3539285) (lf 8560226107782356140102) (lf 963870386419851410)) (node (lf 135802102669463) (lf 1008911876090232848) (lf 135802102669463) (lf 135802102669463)) (node (lf 102158438002440724053245970) (lf 1008918473160114252) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7584194665) (lf 9076473701182937939980) (lf 7584194665) (lf 7584194665))) (node (node (lf 10847144912193109418018) (lf 112161125400592) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1581245) (lf 9298077834343338311710) (lf 1581245) (lf 1581245)) (node (lf 2056413) (lf 1130534357481406472) (lf 2056413) (lf 2056413)) (node (lf 9298276040563618382004) (lf 7674674275065304383502) (lf 9298276040563618382004) (lf 9298276040563618382004)))) (node (node (node (lf 7305658333200028598407) (lf 3482023) (lf 107762206408726) (lf 7305658333200028598407)) (node (lf 1433647) (lf 900827140743299136) (lf 1433647) (lf 1433647)) (node (lf 44535120453701) (lf 1116988373153202222) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369543845) (lf 1130534360702631992) (lf 15369543845) (lf 15369543845))) (node (node (lf 44531361882121) (lf 3506485) (lf 9002839867066505691184) (lf 44531361882121)) (node (lf 16308920467) (lf 15033983072) (lf 16308920467) (lf 16308920467)) (node (lf 8707854107422429315212) (lf 138550679928886) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110016824881924623630630956) (lf 7305658325498614562824) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1220749) (lf 3490145) (lf 129757942218856) (lf 1220749)) (node (lf 66524279136309) (lf 138546787237904) (lf 66524279136309) (lf 66524279136309)) (node (lf 12544308438262509764628) (lf 1008923970718318670) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 132507057856689) (lf 107761535320076) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 11208532105) (lf 1597456) (lf 11208532105) (lf 11208532105)) (node (lf 12953575599) (lf 9150666011339979096094) (lf 12953575599) (lf 12953575599)) (node (lf 16980386013) (lf 1130538755796418572) (lf 16980386013) (lf 16980386013)) (node (lf 135805995245751) (lf 129751902421006) (lf 135805995245751) (lf 135805995245751)))))) (node (node (node (node (node (lf 155653) (lf 9150697582724241866934) (lf 8781713106670514438158) (lf 155653)) (node (lf 12416508041) (lf 864780749256523806) (lf 12416508041) (lf 12416508041)) (node (lf 864796144030826654) (lf 138549069316126) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16980353229) (lf 828740405016592398) (lf 16980353229) (lf 16980353229))) (node (node (lf 4899020805) (lf 3293449) (lf 8781587010278994346006) (lf 4899020805)) (node (lf 61026184060943) (lf 1080969474624847936) (lf 61026184060943) (lf 61026184060943)) (node (lf 57729259986953) (lf 117659421818926) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274567) (lf 16845930564) (lf 7047274567) (lf 7047274567))) (node (node (lf 10035389090457605750796) (lf 3473719) (lf 8707746005082144538672) (lf 10035389090457605750796)) (node (lf 31339638464533) (lf 16107462768) (lf 31339638464533) (lf 31339638464533)) (node (lf 61028197523471) (lf 918839882334961728) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104127639757) (lf 96766150443016) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 120958896734348) (lf 3309923) (lf 134156257230956) (lf 120958896734348)) (node (lf 8120705081) (lf 14362001424) (lf 8120705081) (lf 8120705081)) (node (lf 121510330671253) (lf 1117024657037197390) (lf 121510330671253) (lf 121510330671253)) (node (lf 8892402629997261095088) (lf 9076734909961325903884) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 1597587) (lf 136905775456441) (lf 9002839851673342902292) (lf 1597587)) (node (lf 1044936279761125512) (lf 900827139401121836) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1614019) (lf 8855301941074556616748) (lf 1614019) (lf 1614019)) (node (lf 1585320401457348688) (lf 1130538756333289492) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 1155085) (lf 3391763) (lf 7305703376888051138596) (lf 1155085)) (node (lf 131403384938639) (lf 13423108168) (lf 131403384938639) (lf 131403384938639)) (node (lf 128107132035209) (lf 8265006135112823734324) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781927) (lf 1130537660848177232) (lf 16577781927) (lf 16577781927))) (node (node (lf 5704687637) (lf 3178821) (lf 8707746009480191049784) (lf 5704687637)) (node (lf 134702591025301) (lf 86866653331472) (lf 134702591025301) (lf 134702591025301)) (node (lf 62127843434513) (lf 8855446067257749012544) (lf 62127843434513) (lf 62127843434513)) (node (lf 9298240007368015970476) (lf 114358336749576) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1843393) (lf 3195253) (lf 1843393) (lf 1843393)) (node (lf 516147) (lf 7895990176750040891422) (lf 516147) (lf 516147)) (node (lf 135804116164807) (lf 131955757547606) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329415253) (lf 7305586271203111387150) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 13221568645) (lf 8389566573) (lf 6125057705276382412822) (lf 13221568645)) (node (lf 24741897609229) (lf 1080959579020197934) (lf 24741897609229) (lf 24741897609229)) (node (lf 125907571875973) (lf 9150666019036560490540) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892547) (lf 1130504672680280102) (lf 1892547) (lf 1892547))) (node (node (lf 918828891447050372) (lf 3260709) (lf 8781541981979301953572) (lf 918828891447050372)) (node (lf 62125695672337) (lf 117653516173379) (lf 62125695672337) (lf 62125695672337)) (node (lf 59928551710789) (lf 9298167918430513791028) (lf 59928551710789) (lf 59928551710789)) (node (lf 136905372803301) (lf 6051162634893771505672) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 47830836371475) (lf 3359055) (lf 114362363281476) (lf 47830836371475)) (node (lf 93694038668630720082395158) (lf 1135002771930857488) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 132506252353737) (lf 13422411848) (lf 132506252353737) (lf 132506252353737)) (node (lf 131407344877742) (lf 7674485122781442850828) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 12148056197) (lf 138551552344099) (lf 12148056197) (lf 12148056197)) (node (lf 2056363) (lf 864777995108745246) (lf 2056363) (lf 2056363)) (node (lf 1007709) (lf 138001057775643) (lf 1007709) (lf 1007709)) (node (lf 139104933028069) (lf 7674593210272011567118) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 4765048839) (lf 8120967233) (lf 9002803823975835500566) (lf 4765048839)) (node (lf 103915728511117) (lf 864791194952532022) (lf 103915728511117) (lf 103915728511117)) (node (lf 98531217821735768159698950) (lf 8265006131814288850990) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852564517) (lf 16845766704) (lf 7852564517) (lf 7852564517))) (node (node (lf 86871016292486) (lf 3457327) (lf 114360350015526) (lf 86871016292486)) (node (lf 1080969475564880044) (lf 14362632278) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 121510062301381) (lf 12214452278) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040943787) (lf 7305577260705321746440) (lf 16040943787) (lf 16040943787))) (node (node (lf 3825393685) (lf 3539287) (lf 130855172161606) (lf 3825393685)) (node (lf 135802505322647) (lf 963880277192015888) (lf 135802505322647) (lf 135802505322647)) (node (lf 14430134419) (lf 116561923440716) (lf 14430134419) (lf 14430134419)) (node (lf 62129722499121) (lf 90169349013516) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11745419399) (lf 116559171977232) (lf 11745419399) (lf 11745419399)) (node (lf 1548461) (lf 1116979577060179998) (lf 1548461) (lf 1548461)) (node (lf 2056403) (lf 1130500272888872972) (lf 2056403) (lf 2056403)) (node (lf 66528440377399) (lf 107761669537806) (lf 66528440377399) (lf 66528440377399))))) (node (node (node (node (lf 1138821) (lf 8121147509) (lf 8559964871516177481748) (lf 1138821)) (node (lf 11879620745) (lf 954852741804097566) (lf 11879620745) (lf 11879620745)) (node (lf 4362543153) (lf 8264925065921484406828) (lf 4362543153) (lf 4362543153)) (node (lf 6510338135) (lf 16845488142) (lf 6510338135) (lf 6510338135))) (node (node (lf 13490004101) (lf 3490059) (lf 130851950936086) (lf 13490004101)) (node (lf 91277957943850287122169870) (lf 12885426211) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 57729796874249) (lf 9150666020136072118318) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927719) (lf 1130537660042870852) (lf 7449927719) (lf 7449927719))) (node (node (lf 1543675923) (lf 3440955) (lf 114361021104176) (lf 1543675923)) (node (lf 93091568025198314593337380) (lf 1135043458626453624) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 100949364644900102929465358) (lf 112163071557696) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057823949) (lf 7231952413996934955016) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10551960982613777399830) (lf 3228009) (lf 8781713156148537688168) (lf 10551960982613777399830)) (node (lf 12953526455) (lf 16643981328) (lf 12953526455) (lf 12953526455)) (node (lf 990909030104334484) (lf 16912449614) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7986913395) (lf 8707908114877520871436) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1409359877) (lf 136905708437688) (lf 8560172037099036901396) (lf 1409359877)) (node (lf 3154485291) (lf 1080971124496269356) (lf 3154485291) (lf 3154485291)) (node (lf 1613893) (lf 109962706092076) (lf 1613893) (lf 1613893)) (node (lf 843877) (lf 1130504671606538262) (lf 843877) (lf 843877))) (node (node (lf 42332338626565) (lf 3473689) (lf 9002803831672416895012) (lf 42332338626565)) (node (lf 8781505959783715651726) (lf 112155421147203) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1044945627757707400) (lf 105565196386356) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 66528037642313) (lf 16846274670) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 12147925125) (lf 3342661) (lf 8560226100085774745656) (lf 12147925125)) (node (lf 9002857885867424759972) (lf 783720896249823248) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53331750395921) (lf 9150666030031676768320) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856929871) (lf 9076734907762302648328) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 417827) (lf 3342711) (lf 417827) (lf 417827)) (node (lf 1007667) (lf 9297942726354516951070) (lf 1007667) (lf 1007667)) (node (lf 122609976533143) (lf 9298240000213807661152) (lf 122609976533143) (lf 122609976533143)) (node (lf 68727597867061) (lf 8781325797102559870990) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 13221666949) (lf 1139548161054703804) (lf 90170020102166) (lf 13221666949)) (node (lf 59926672416781) (lf 11677491246) (lf 59926672416781) (lf 59926672416781)) (node (lf 8412670172896167502018) (lf 138550008840236) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925283) (lf 16845684774) (lf 1925283) (lf 1925283))) (node (node (lf 25840603766799) (lf 3211559) (lf 135250937036836) (lf 25840603766799)) (node (lf 11216124835161333678096) (lf 138549404860494) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 100344827939109294114947140) (lf 138550545711156) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16712016101) (lf 76974940848136) (lf 16712016101) (lf 16712016101))) (node (node (lf 118209782145171) (lf 3178833) (lf 129755526299716) (lf 118209782145171)) (node (lf 101717107957911) (lf 864791188308672528) (lf 101717107957911) (lf 101717107957911)) (node (lf 131956429430984) (lf 9150593976835685220424) (lf 131956429430984) (lf 131956429430984)) (node (lf 62129856946225) (lf 9076437672385918910476) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 125906229502117) (lf 94568939094032) (lf 125906229502117) (lf 125906229502117)) (node (lf 8389140541) (lf 7527172388865490616350) (lf 8389140541) (lf 8389140541)) (node (lf 680011) (lf 1130494775062216712) (lf 680011) (lf 680011)) (node (lf 136905641205941) (lf 7674638246268285353998) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 13355786375) (lf 3187075) (lf 7674674279463350894614) (lf 13355786375)) (node (lf 130304812884109) (lf 1008906383028650038) (lf 130304812884109) (lf 130304812884109)) (node (lf 127008023044231) (lf 105564793733166) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638241477) (lf 1130537658700693552) (lf 15638241477) (lf 15638241477))) (node (node (lf 9346855575561) (lf 3211569) (lf 130853024677926) (lf 9346855575561)) (node (lf 7717969971) (lf 1117015863829921888) (lf 7717969971) (lf 7717969971)) (node (lf 130306155323533) (lf 8855401025763917086774) (lf 130306155323533) (lf 130306155323533)) (node (lf 68726792478765) (lf 6124994647185017716744) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 153933104447496) (lf 3473755) (lf 129756331606096) (lf 153933104447496)) (node (lf 9076653869361651925142) (lf 13422362640) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327135158341) (lf 9150593979034708475980) (lf 64327135158341) (lf 64327135158341)) (node (lf 7583965233) (lf 7674638245168773726220) (lf 7583965233) (lf 7583965233))) (node (node (lf 15503515783) (lf 123151745310736) (lf 15503515783) (lf 15503515783)) (node (lf 4362592311) (lf 116558836432926) (lf 4362592311) (lf 4362592311)) (node (lf 6510321741) (lf 1130511268005314572) (lf 6510321741) (lf 6510321741)) (node (lf 113038991888536552793096246) (lf 108861181181966) (lf 113038991888536552793096246) (lf 113038991888536552793096246))))) (node (node (node (node (lf 1138823) (lf 8121147449) (lf 7305649324896429572116) (lf 1138823)) (node (lf 15637717129) (lf 1116999920575774750) (lf 15637717129) (lf 15637717129)) (node (lf 12953559225) (lf 8264952087519248678956) (lf 12953559225) (lf 12953559225)) (node (lf 6376054815) (lf 1130538755930636302) (lf 6376054815) (lf 6376054815))) (node (node (lf 80396297311661228071944203) (lf 3244303) (lf 8781695096670051434518) (lf 80396297311661228071944203)) (node (lf 97318524477583) (lf 918844286085726280) (lf 97318524477583) (lf 97318524477583)) (node (lf 128106595147973) (lf 136351119769646) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040927463) (lf 1130531063107223622) (lf 16040927463) (lf 16040927463))) (node (node (lf 14161191059) (lf 3350935) (lf 127555160834096) (lf 14161191059)) (node (lf 134702591025331) (lf 16912769148) (lf 134702591025331) (lf 134702591025331)) (node (lf 53331750412365) (lf 1135012667535769664) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057627309) (lf 8560117987306438590472) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12819095703) (lf 3506539) (lf 12819095703) (lf 12819095703)) (node (lf 136902151184565) (lf 7084324430306089467934) (lf 136902151184565) (lf 136902151184565)) (node (lf 1761367) (lf 9298239993616737894484) (lf 1761367) (lf 1761367)) (node (lf 16443662547) (lf 6789068429939049660430) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 2483134469) (lf 2056315) (lf 127553281785876) (lf 2483134469)) (node (lf 11611234443) (lf 11544059948) (lf 11611234443) (lf 11611234443)) (node (lf 97926681079912863791333380) (lf 1135001672419491884) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 106994141370981130044981282) (lf 16845553686) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 81000834017446539126980612) (lf 3408159) (lf 9076626836764408348708) (lf 81000834017446539126980612)) (node (lf 35737416622125) (lf 1080976071694614604) (lf 35737416622125) (lf 35737416622125)) (node (lf 5302231115) (lf 9298077846437966217268) (lf 5302231115) (lf 5302231115)) (node (lf 13282196226605860044872) (lf 1130534363923857512) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1237015) (lf 3342663) (lf 129754720993336) (lf 1237015)) (node (lf 1499191) (lf 1080958476085461008) (lf 1499191) (lf 1499191)) (node (lf 62127843385361) (lf 136352327729216) (lf 62127843385361) (lf 62127843385361)) (node (lf 61029808201775) (lf 134149546344456) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 1466531) (lf 3375485) (lf 1466531) (lf 1466531)) (node (lf 1548467) (lf 7084369466302363254814) (lf 1548467) (lf 1548467)) (node (lf 999917328870719638) (lf 138553498501216) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68727329169461) (lf 7231862345302922264590) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 1543577607) (lf 8389599345) (lf 7674593214670058078230) (lf 1543577607)) (node (lf 90673421184014633310388236) (lf 900827139937992756) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8412670172895966150788) (lf 7379517380278345973806) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 1130537658029604902) (lf 1876069) (lf 1876069))) (node (node (lf 81604190059559036492267526) (lf 3326247) (lf 96768163708966) (lf 81604190059559036492267526)) (node (lf 132503030849709) (lf 1008922871206674499) (lf 132503030849709) (lf 132503030849709)) (node (lf 100344827939107644646129676) (lf 900819986267308086) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16712016073) (lf 6493893499862860808200) (lf 16712016073) (lf 16712016073))) (node (node (lf 118209782145159) (lf 3424597) (lf 8707908145663846449220) (lf 118209782145159)) (node (lf 135802505339063) (lf 918839882200645648) (lf 135802505339063) (lf 135802505339063)) (node (lf 7718215763) (lf 136352864600136) (lf 7718215763) (lf 7718215763)) (node (lf 7584211025) (lf 7674521151578461880332) (lf 7584211025) (lf 7584211025))) (node (node (lf 30239724199943) (lf 107215269134352) (lf 30239724199943) (lf 30239724199943)) (node (lf 11658900736126696718380) (lf 9298059819944828796958) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 1827037) (lf 16845438984) (lf 1827037) (lf 1827037)) (node (lf 139104664330421) (lf 8781442890692871716878) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 11208417415) (lf 3326211) (lf 9002839852772854530070) (lf 11208417415)) (node (lf 8707709976289488486540) (lf 12215148598) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8486466154191170060422) (lf 963865983540903982) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676901) (lf 16845832248) (lf 15906676901) (lf 15906676901))) (node (node (lf 44531361898505) (lf 3391797) (lf 7674674293757002055728) (lf 44531361898505)) (node (lf 16308936883) (lf 15033172003) (lf 16308936883) (lf 16308936883)) (node (lf 8117504253868195217548) (lf 123157516910646) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68726792429613) (lf 8707538817509052563464) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 253979) (lf 3408225) (lf 8707908152260916215888) (lf 253979)) (node (lf 1515577) (lf 13690830864) (lf 1515577) (lf 1515577)) (node (lf 12544200348022960848916) (lf 136353133035596) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 132507192074449) (lf 101164465455116) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 8486322024707295297670) (lf 136352529055760) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4228309023) (lf 117658348077086) (lf 4228309023) (lf 4228309023)) (node (lf 8389369933) (lf 1130533258238197772) (lf 8389369933) (lf 8389369933)) (node (lf 136905775440087) (lf 9002947934765865107470) (lf 136905775440087) (lf 136905775440087))))) (node (node (node (node (lf 1204363) (lf 66528306077753) (lf 7305739396888977145876) (lf 1204363)) (node (lf 15637880969) (lf 13087522846) (lf 15637880969) (lf 15637880969)) (node (lf 565315) (lf 8855256905078282829868) (lf 565315) (lf 565315)) (node (lf 14967038111) (lf 1130511268542185492) (lf 14967038111) (lf 14967038111))) (node (node (lf 11476787339) (lf 3457297) (lf 7305658340891777351716) (lf 11476787339)) (node (lf 96218744414351) (lf 1080973874818842696) (lf 96218744414351) (lf 96218744414351)) (node (lf 128106595147913) (lf 9150404814656219037748) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577847527) (lf 1130538759688732742) (lf 16577847527) (lf 16577847527))) (node (node (lf 945853788350218387) (lf 3473729) (lf 8707908134668730171440) (lf 945853788350218387)) (node (lf 103916265447573) (lf 783713199668314128) (lf 103916265447573) (lf 103916265447573)) (node (lf 62127843434569) (lf 9298113881832055013440) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104127393965) (lf 107761266884616) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 999903581552427150) (lf 3244399) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 499763) (lf 8855211861385427648542) (lf 499763) (lf 499763)) (node (lf 12617996332616565440534) (lf 138552693194836) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16309182643) (lf 8559955861018387841038) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 4630814725) (lf 2072827) (lf 135249863294996) (lf 4630814725)) (node (lf 15771984011) (lf 900815593925050414) (lf 15771984011) (lf 15771984011)) (node (lf 125907840344261) (lf 117659287601196) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876163) (lf 1130537656955863062) (lf 1876163) (lf 1876163))) (node (node (lf 11610988677) (lf 3522847) (lf 8707745998485074772004) (lf 11610988677)) (node (lf 62126769446959) (lf 13690830915) (lf 62126769446959) (lf 62126769446959)) (node (lf 13758980235) (lf 116560312827956) (lf 13758980235) (lf 13758980235)) (node (lf 16175145191) (lf 1130537662861443182) (lf 16175145191) (lf 16175145191))) (node (node (lf 2080563207) (lf 3440973) (lf 9076843020541638803512) (lf 2080563207)) (node (lf 65424767508503) (lf 954858784151683088) (lf 65424767508503) (lf 65424767508503)) (node (lf 101553901350691461298454544) (lf 963880277192065096) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 131957436268774) (lf 8781713103371979554824) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 10773348927598900822020) (lf 3473789) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1564843) (lf 8855256897381701435422) (lf 1564843) (lf 1564843)) (node (lf 9076798001593970114710) (lf 138555109113976) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641320661) (lf 8781388847497343172622) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 2617368583) (lf 8389533761) (lf 7674638250666331865110) (lf 2617368583)) (node (lf 130304007577771) (lf 1116999922052169780) (lf 130304007577771) (lf 130304007577771)) (node (lf 47833655336967) (lf 8264961095818015064110) (lf 47833655336967) (lf 47833655336967)) (node (lf 7047258149) (lf 1130504673351368752) (lf 7047258149) (lf 7047258149))) (node (node (lf 81605370723245044522893318) (lf 3506477) (lf 9076626837863919976486) (lf 81605370723245044522893318)) (node (lf 12953460909) (lf 1135023662652096579) (lf 12953460909) (lf 12953460909)) (node (lf 114912724082829) (lf 9298077847537477845046) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040960235) (lf 78074452492296) (lf 16040960235) (lf 16040960235))) (node (node (lf 963870385950048390) (lf 3359063) (lf 8707800060372300988486) (lf 963870385950048390)) (node (lf 100617327796375) (lf 1080969471201902608) (lf 100617327796375) (lf 100617327796375)) (node (lf 14430150867) (lf 1080976068271784012) (lf 14430150867) (lf 14430150867)) (node (lf 62129722695761) (lf 6125057699778824273932) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10847144907794593103878) (lf 112155286855696) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16980123837) (lf 112160789856286) (lf 16980123837) (lf 16980123837)) (node (lf 1827027) (lf 1130538755527983112) (lf 1827027) (lf 1827027)) (node (lf 9150688575524852891828) (lf 101164599672846) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 1122313) (lf 3514795) (lf 7674737329858134196246) (lf 1122313)) (node (lf 26941189349415) (lf 105564055650368) (lf 26941189349415) (lf 26941189349415)) (node (lf 57729259987013) (lf 1135002771931119662) (lf 57729259987013) (lf 57729259987013)) (node (lf 9003074085041038983332) (lf 1130537659237564472) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 44533509398541) (lf 3522869) (lf 9076626843361478115376) (lf 44533509398541)) (node (lf 8929043885775664726162) (lf 1117024657037197347) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854109071898083468) (lf 900825483825446976) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 110016382146554406048989228) (lf 91268592222216) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1548437) (lf 3514795) (lf 130857453863016) (lf 1548437)) (node (lf 4362543159) (lf 638992) (lf 4362543159) (lf 4362543159)) (node (lf 134704470319301) (lf 1080981565829988430) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507057660081) (lf 8707745985290935238668) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 15637733541) (lf 774708756708950046) (lf 15637733541) (lf 15637733541)) (node (lf 12953575583) (lf 9298239963929923944478) (lf 12953575583) (lf 12953575583)) (node (lf 1843421) (lf 666610818430959630) (lf 1843421) (lf 1843421)) (node (lf 135805189939383) (lf 130851414065166) (lf 135805189939383) (lf 135805189939383)))))) (node (node (node (node (node (lf 155659) (lf 1117028512710705334) (lf 6789077440436839301140) (lf 155659)) (node (lf 15637880999) (lf 900827138461597726) (lf 15637880999) (lf 15637880999)) (node (lf 1581121) (lf 6715398563727063498796) (lf 1581121) (lf 1581121)) (node (lf 1810637) (lf 1130504671069667342) (lf 1810637) (lf 1810637))) (node (node (lf 4899086345) (lf 3326217) (lf 9076734915458884042774) (lf 4899086345)) (node (lf 25841409253391) (lf 1080969471201927232) (lf 25841409253391) (lf 25841409253391)) (node (lf 57729796874309) (lf 8855446057362144362542) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 1130531062973005892) (lf 7047274535) (lf 7047274535))) (node (node (lf 10035389090457605750792) (lf 3506487) (lf 7674737344151785357360) (lf 10035389090457605750792)) (node (lf 64325255864357) (lf 16107044931) (lf 64325255864357) (lf 64325255864357)) (node (lf 100949364644900102929465414) (lf 7822338327135587500096) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127639725) (lf 8560081958509419560968) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1302559) (lf 3342691) (lf 135255768875116) (lf 1302559)) (node (lf 106115288719541) (lf 1117015860944044048) (lf 106115288719541) (lf 106115288719541)) (node (lf 134705007206549) (lf 16107044942) (lf 134705007206549) (lf 134705007206549)) (node (lf 1085498367919390896) (lf 127552744914956) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 7158066364012550996100) (lf 136905641238713) (lf 7305793440084505690132) (lf 7158066364012550996100)) (node (lf 1044936280432230536) (lf 918841537910636588) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1630403) (lf 9150449846254446313516) (lf 1630403) (lf 1630403)) (node (lf 15101321425) (lf 1130494776001740822) (lf 15101321425) (lf 15101321425))) (node (node (lf 24740152582155) (lf 3375385) (lf 96768029491236) (lf 24740152582155)) (node (lf 7010555477762724118670) (lf 13422362691) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1044949476249747652) (lf 8855301945472603127860) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15503777959) (lf 1130538760359821392) (lf 15503777959) (lf 15503777959))) (node (node (lf 12147925139) (lf 3195205) (lf 108863999754296) (lf 12147925139)) (node (lf 103915996881045) (lf 1116979577059786768) (lf 103915996881045) (lf 103915996881045)) (node (lf 53331750395977) (lf 9150593972437638709312) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298226494919463764140) (lf 8560226073697495678984) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 15033958558) (lf 3277173) (lf 15033958558) (lf 15033958558)) (node (lf 516139) (lf 8264925058224903012382) (lf 516139) (lf 516139)) (node (lf 118211661586583) (lf 136353804124246) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329415221) (lf 7674521152677973508110) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 11074117765) (lf 114852565098911132447113276) (lf 6493992586751244533782) (lf 11074117765)) (node (lf 59926403964965) (lf 1080971124630487086) (lf 59926403964965) (lf 59926403964965)) (node (lf 125908377247941) (lf 9298239971626505338924) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892515) (lf 1130511269750145062) (lf 1892515) (lf 1892515))) (node (node (lf 1171471) (lf 3309861) (lf 114360215797796) (lf 1171471)) (node (lf 62126769446929) (lf 131952334995534) (lf 62126769446929) (lf 62126769446929)) (node (lf 59928820162629) (lf 123157382692916) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789388489) (lf 6493884492663606050824) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 47832447049751) (lf 3408207) (lf 8560226106682844512324) (lf 47832447049751)) (node (lf 93696104730989123407855654) (lf 11677319184) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123159329734856) (lf 8265096218100487585864) (lf 123159329734856) (lf 123159329734856)) (node (lf 1974385) (lf 78074720927756) (lf 1974385) (lf 1974385))) (node (node (lf 15369412773) (lf 89620801110032) (lf 15369412773) (lf 15369412773)) (node (lf 1126004373065187498) (lf 9150449838557864919070) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 778323) (lf 2056219) (lf 778323) (lf 778323)) (node (lf 139104933028053) (lf 91268994875406) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 9597689991) (lf 7584096321) (lf 9076590800270807924758) (lf 9597689991)) (node (lf 130304007577741) (lf 900819991971561526) (lf 130304007577741) (lf 130304007577741)) (node (lf 127008023060679) (lf 8855301942174068244526) (lf 127008023060679) (lf 127008023060679)) (node (lf 6778560549) (lf 1130531061630828592) (lf 6778560549) (lf 6778560549))) (node (node (lf 95667109314694) (lf 3506479) (lf 8781587019075087368230) (lf 95667109314694)) (node (lf 1466419) (lf 14362001475) (lf 1466419) (lf 1466419)) (node (lf 130306155323589) (lf 8265096208204882935862) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224444023324234301610) (lf 7674512142180183867400) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3825393673) (lf 3359067) (lf 134153707094086) (lf 3825393673)) (node (lf 135801968320663) (lf 1008916274136809488) (lf 135801968320663) (lf 135801968320663)) (node (lf 16309182611) (lf 9150548943038434689100) (lf 16309182611) (lf 16309182611)) (node (lf 7584161873) (lf 6789149493632830849036) (lf 7584161873) (lf 7584161873))) (node (node (lf 15503581351) (lf 116553870237712) (lf 15503581351) (lf 15503581351)) (node (lf 16980091053) (lf 1134993975838097438) (lf 16980091053) (lf 16980091053)) (node (lf 2056395) (lf 828739301008433164) (lf 2056395) (lf 2056395)) (node (lf 66528440279095) (lf 8707745986390446866446) (lf 66528440279095) (lf 66528440279095))))) (node (node (node (node (lf 1204357) (lf 66528440393833) (lf 8707538824106122330132) (lf 1204357)) (node (lf 15637815461) (lf 1080953531370700830) (lf 15637815461) (lf 15637815461)) (node (lf 11806208975238779568176) (lf 8855220876281263800364) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6510338127) (lf 1130531059349127182) (lf 6510338127) (lf 6510338127))) (node (node (lf 109960357789828) (lf 3195149) (lf 134150485868566) (lf 109960357789828)) (node (lf 97318524510375) (lf 12886237248) (lf 97318524510375) (lf 97318524510375)) (node (lf 12101532530700077023240) (lf 9298239972726016966702) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7986798663) (lf 1130538759554515012) (lf 7986798663) (lf 7986798663))) (node (node (lf 82814444134824463330082835) (lf 3473723) (lf 8560226095687728234544) (lf 82814444134824463330082835)) (node (lf 93091568025198314593337364) (lf 16644333688) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 100949364644900102929432590) (lf 954868679756595264) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057823917) (lf 7305739390291907379208) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10551960982613777399822) (lf 3260777) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 136902151184567) (lf 16912449552) (lf 136902151184567) (lf 136902151184567)) (node (lf 1098999269653364884) (lf 117661971955796) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7986896947) (lf 8781695091172493295628) (lf 7986896947) (lf 7986896947)))) (node (node (node (lf 2483101701) (lf 1121531563521933496) (lf 7674737328758622568468) (lf 2483101701)) (node (lf 3020251147) (lf 1116987276527599660) (lf 3020251147) (lf 3020251147)) (node (lf 46734412161093) (lf 8265060173910305767468) (lf 46734412161093) (lf 46734412161093)) (node (lf 942181) (lf 1130511268676403222) (lf 942181) (lf 942181))) (node (node (lf 42334217707533) (lf 3490073) (lf 9076590807967389319204) (lf 42334217707533)) (node (lf 8781505959783715618958) (lf 112163272900684) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1044949476249747592) (lf 900818886755680308) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13282196226605860044900) (lf 16846323828) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 14295408773) (lf 3162439) (lf 8781587028970692018232) (lf 14295408773)) (node (lf 9002857885867424759956) (lf 864785690750451728) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 62127843418129) (lf 9298239982621621616704) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856897103) (lf 127552476479496) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1351843) (lf 3449251) (lf 1351843) (lf 1351843)) (node (lf 1007659) (lf 95668115193886) (lf 1007659) (lf 1007659)) (node (lf 135804653068439) (lf 131956428636256) (lf 135804653068439) (lf 135804653068439)) (node (lf 66528305913909) (lf 9076473702282449567758) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 13221798021) (lf 1139548161054572732) (lf 8560027923010472411158) (lf 13221798021)) (node (lf 59926403915789) (lf 13087653934) (lf 59926403915789) (lf 59926403915789)) (node (lf 7822338331541218279556) (lf 8264952088618760306734) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990851) (lf 1130531060959739942) (lf 1990851) (lf 1990851))) (node (node (lf 43432789811215) (lf 3227943) (lf 6789194543922755797030) (lf 43432789811215)) (node (lf 11216124835161333661712) (lf 1335374) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 100344237589254090412032012) (lf 8265006136212335362102) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136905372803273) (lf 9076428662987640897544) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 100615985488007) (lf 3244369) (lf 130855037943876) (lf 100615985488007)) (node (lf 135802102669491) (lf 900819985864507408) (lf 135802102669491) (lf 135802102669491)) (node (lf 1080987069898653896) (lf 9298167929425630068808) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 7584211049) (lf 81373255860236) (lf 7584211049) (lf 7584211049))) (node (node (lf 125906229436549) (lf 107213926793232) (lf 125906229436549) (lf 125906229436549)) (node (lf 4094074925) (lf 7896107270340352737310) (lf 4094074925) (lf 4094074925)) (node (lf 679963) (lf 1130500272620437512) (lf 679963) (lf 679963)) (node (lf 136905641074869) (lf 96766553096206) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 10134610055) (lf 3195139) (lf 101165136543766) (lf 10134610055)) (node (lf 6936768500368374268044) (lf 1008913531129298998) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1035945575462789314) (lf 109962840309806) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638241445) (lf 1130538758212337712) (lf 15638241445) (lf 15638241445))) (node (node (lf 26939175854093) (lf 3244337) (lf 135251071254566) (lf 26939175854093)) (node (lf 92487031301390908245950482) (lf 1117015865977405536) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121509793800333) (lf 117659958689846) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727060930637) (lf 7305586267904576503816) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 153935386165268) (lf 3539291) (lf 130855843250256) (lf 153935386165268)) (node (lf 9076626847213796245654) (lf 112155421147152) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 64327672045637) (lf 9298167931624653324364) (lf 64327672045637) (lf 64327672045637)) (node (lf 132507192107241) (lf 96766418878476) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 100617059360903) (lf 131952334995472) (lf 100617059360903) (lf 100617059360903)) (node (lf 4362592303) (lf 8265105202209998159902) (lf 4362592303) (lf 4362592303)) (node (lf 8389402717) (lf 1130512367516958732) (lf 8389402717) (lf 8389402717)) (node (lf 13798700558169410289718) (lf 8560181040999756775438) (lf 13798700558169410289718) (lf 13798700558169410289718))))) (node (node (node (node (lf 1204359) (lf 66528440295481) (lf 90169885884436) (lf 1204359)) (node (lf 12416589961) (lf 1134996726899245086) (lf 12416589961) (lf 12416589961)) (node (lf 12953526449) (lf 9297969755648862617644) (lf 12953526449) (lf 12953526449)) (node (lf 6375989279) (lf 1130485979774369812) (lf 6375989279) (lf 6375989279))) (node (node (lf 9597722763) (lf 3375377) (lf 6494001601647080685604) (lf 9597722763)) (node (lf 105015240155279) (lf 918844288233209928) (lf 105015240155279) (lf 105015240155279)) (node (lf 110514274869385) (lf 138550143057966) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577798375) (lf 1130533262130511942) (lf 16577798375) (lf 16577798375))) (node (node (lf 12013723795) (lf 3375425) (lf 129754184122416) (lf 12013723795)) (node (lf 99517816152213) (lf 16912449603) (lf 99517816152213) (lf 99517816152213)) (node (lf 62127843434573) (lf 12885540928) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104127590605) (lf 8707691939896383438856) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14966579351) (lf 3178861) (lf 14966579351) (lf 14966579351)) (node (lf 16711622837) (lf 7379472335485979164702) (lf 16711622837) (lf 16711622837)) (node (lf 65426781003847) (lf 131955623329876) (lf 65426781003847) (lf 65426781003847)) (node (lf 16443662515) (lf 7305577264003856629774) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 4630618117) (lf 1024123) (lf 129752305074196) (lf 4630618117)) (node (lf 15772000427) (lf 11543273516) (lf 15772000427) (lf 15772000427)) (node (lf 97926681115941660810297348) (lf 11543363628) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892581) (lf 1130531059885998102) (lf 1892581) (lf 1892581))) (node (node (lf 11610988683) (lf 3440927) (lf 7305793448880598712356) (lf 11610988683)) (node (lf 26941189365777) (lf 1080976073842098252) (lf 26941189365777) (lf 26941189365777)) (node (lf 7181279307) (lf 112162266251316) (lf 7181279307) (lf 7181279307)) (node (lf 13282196226605860028488) (lf 1130538761970434152) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 2080563219) (lf 3457353) (lf 130854232637496) (lf 2080563219)) (node (lf 31339772796967) (lf 11543085072) (lf 31339772796967) (lf 31339772796967)) (node (lf 62128917192721) (lf 138551351017536) (lf 62128917192721) (lf 62128917192721)) (node (lf 13503521126143666995246) (lf 135249057988616) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1351717) (lf 3391869) (lf 1351717) (lf 1351717)) (node (lf 1548459) (lf 7527091324072197799966) (lf 1548459) (lf 1548459)) (node (lf 1108007568553951382) (lf 9298276037806919712880) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 112434676557187077582389300) (lf 7305649321597894688782) (lf 112434676557187077582389300) (lf 112434676557187077582389300)))) (node (node (node (lf 2617319431) (lf 8389599329) (lf 91269531746326) (lf 2617319431)) (node (lf 90673421238059478307651596) (lf 1008905283517022260) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1630279) (lf 7527091332868290822190) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 1130538757541249062) (lf 7315726437) (lf 7315726437))) (node (node (lf 81605370651179753903570950) (lf 3375405) (lf 8560081975002093977638) (lf 81605370651179753903570950)) (node (lf 12953460911) (lf 1080980469741125716) (lf 12953460911) (lf 12953460911)) (node (lf 100344827939109294114897932) (lf 8265042165009354391606) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9150666052579048063176) (lf 6789041405042750504968) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 819742003734659206) (lf 3473749) (lf 8781713136357328388164) (lf 819742003734659206)) (node (lf 101717107859607) (lf 105558351282192) (lf 101717107859607) (lf 101717107859607)) (node (lf 5704933395) (lf 138551887888456) (lf 5704933395) (lf 5704933395)) (node (lf 7584210993) (lf 82472767504396) (lf 7584210993) (lf 7584210993))) (node (node (lf 56628540203047) (lf 109962102112272) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953559221) (lf 109961766567966) (lf 12953559221) (lf 12953559221)) (node (lf 1810643) (lf 1130531058946473992) (lf 1810643) (lf 1810643)) (node (lf 9298276040563618513108) (lf 9076590795872761413646) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 13355901063) (lf 3350935) (lf 9076626829067826954262) (lf 13355901063)) (node (lf 8707709974640019669132) (lf 12214362166) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1035945575395639430) (lf 1008901980485697582) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547845) (lf 1044936276874952760) (lf 16443547845) (lf 16443547845))) (node (node (lf 44533509398543) (lf 3424565) (lf 101166881374256) (lf 44533509398543)) (node (lf 12282388627) (lf 15033720928) (lf 12282388627) (lf 12282388627)) (node (lf 8707800064226900869260) (lf 131953610063926) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68726792233005) (lf 9076473698983914684424) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 221203) (lf 3440993) (lf 8781695128555888640080) (lf 221203)) (node (lf 35737953558581) (lf 131948912164880) (lf 35737953558581) (lf 35737953558581)) (node (lf 12544308438262509879316) (lf 138552156323916) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 132507191877809) (lf 8707691942095406694412) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11879637157) (lf 1335312) (lf 11879637157) (lf 11879637157)) (node (lf 4228243487) (lf 9298167906335885885470) (lf 4228243487) (lf 4228243487)) (node (lf 15101305045) (lf 1130534357749841932) (lf 15101305045) (lf 15101305045)) (node (lf 136905775440055) (lf 9076734911060837531662) (lf 136905775440055) (lf 136905775440055))))) (node (node (node (node (lf 1335435) (lf 8121032761) (lf 7674674278363839266836) (lf 1335435)) (node (lf 828759099600830600) (lf 783720904101576748) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 581699) (lf 100067101294636) (lf 581699) (lf 581699)) (node (lf 123160269340830) (lf 1130512368053829652) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 13624270987) (lf 3490065) (lf 91270471270436) (lf 13624270987)) (node (lf 131403384971407) (lf 1117002666804314147) (lf 131403384971407) (lf 131403384971407)) (node (lf 128107132035269) (lf 100067638165556) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911047) (lf 16846028880) (lf 16040911047) (lf 16040911047))) (node (node (lf 1220629) (lf 3506497) (lf 7674728341350577111096) (lf 1220629)) (node (lf 134702859493557) (lf 819741997224149008) (lf 134702859493557) (lf 134702859493557)) (node (lf 44535523123217) (lf 116561118134336) (lf 44535523123217) (lf 44535523123217)) (node (lf 9298240007368016167116) (lf 8707745983091911983112) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1581215) (lf 3285391) (lf 1581215) (lf 1581215)) (node (lf 499755) (lf 94568603549726) (lf 499755) (lf 499755)) (node (lf 12618104422856248672278) (lf 8855446079352376918102) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9224480056519836713138) (lf 6124994650483552600078) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 9463472261) (lf 2056435) (lf 9003056024455457079316) (lf 9463472261)) (node (lf 8633859947400709554314) (lf 900827139535339566) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 112713432342661) (lf 8855446056262632734764) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876131) (lf 1130538756467507222) (lf 1876131) (lf 1876131))) (node (node (lf 13758472325) (lf 3178789) (lf 108862657576996) (lf 13758472325)) (node (lf 62125695688721) (lf 13691805772) (lf 62125695688721) (lf 62125695688721)) (node (lf 15772246155) (lf 8855401024664405458996) (lf 15772246155) (lf 15772246155)) (node (lf 136904835915977) (lf 1130538762373087342) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 3691241495) (lf 3457357) (lf 9076870042139403075640) (lf 3691241495)) (node (lf 30239992635415) (lf 1008901980485435408) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709085556937) (lf 1008916274136858696) (lf 123709085556937) (lf 123709085556937)) (node (lf 1080995317913796782) (lf 6051171644292049518604) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12148121765) (lf 3539325) (lf 12148121765) (lf 12148121765)) (node (lf 2056383) (lf 9150404802561591132190) (lf 2056383) (lf 2056383)) (node (lf 778333) (lf 137998104748044) (lf 778333) (lf 778333)) (node (lf 136905641320629) (lf 6494001589552452780046) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 4764852231) (lf 8389402689) (lf 96767089967126) (lf 4764852231)) (node (lf 130303739125925) (lf 1135014320561684532) (lf 130303739125925) (lf 130303739125925)) (node (lf 47834057990151) (lf 9150404811357684154414) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315693637) (lf 1130511270421233712) (lf 7315693637) (lf 7315693637))) (node (node (lf 96217938911371) (lf 3522861) (lf 107763280150566) (lf 96217938911371)) (node (lf 16174686381) (lf 1135023667417153620) (lf 16174686381) (lf 16174686381)) (node (lf 130305886871749) (lf 112162400469046) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726091) (lf 9002650693891923230728) (lf 15906726091) (lf 15906726091))) (node (node (lf 963870386419851398) (lf 3408215) (lf 8781587036667273412678) (lf 963870386419851398)) (node (lf 135801968418983) (lf 1116998268757737488) (lf 135801968418983) (lf 135801968418983)) (node (lf 16309199059) (lf 13690847308) (lf 16309199059) (lf 16309199059)) (node (lf 62129722695729) (lf 6493992581253686394892) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10847144912192639614982) (lf 112163272884240) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12685058221) (lf 963857187447881758) (lf 12685058221) (lf 12685058221)) (node (lf 1827019) (lf 1130481581190922252) (lf 1827019) (lf 1827019)) (node (lf 9298262528114529304756) (lf 8560117990604973473806) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 1140924423) (lf 3547567) (lf 108861718052886) (lf 1140924423)) (node (lf 26941189349391) (lf 954868685058244672) (lf 26941189349391) (lf 26941189349391)) (node (lf 40136939708425) (lf 11677581358) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 1130538758749208632) (lf 1892455) (lf 1892455))) (node (node (lf 44533509398537) (lf 3359031) (lf 7305793455477668479024) (lf 44533509398537)) (node (lf 1482805) (lf 1117024659922944112) (lf 1482805) (lf 1482805)) (node (lf 61028331806791) (lf 8265042170506912530496) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104396091627) (lf 6789194527430081380360) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1810581) (lf 3539297) (lf 134155988795496) (lf 1810581)) (node (lf 8120639543) (lf 1135023662652096528) (lf 8120639543) (lf 8120639543)) (node (lf 117112149942421) (lf 1117010363385823310) (lf 117112149942421) (lf 117112149942421)) (node (lf 132506789224625) (lf 108861046964236) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12416589991) (lf 783715955963707422) (lf 12416589991) (lf 12416589991)) (node (lf 12819292335) (lf 131951999451166) (lf 12819292335) (lf 12819292335)) (node (lf 14832804045) (lf 1130494775464869902) (lf 14832804045) (lf 14832804045)) (node (lf 1117028513516142806) (lf 135249460641806) (lf 1117028513516142806) (lf 1117028513516142806)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1112522164304265398) (lf 7674521155976508391444) (lf 77978150488493595035746308)) (node (lf 15637733513) (lf 918821190502998046) (lf 15637733513) (lf 15637733513)) (node (lf 4362592313) (lf 7084333445201925619756) (lf 4362592313) (lf 4362592313)) (node (lf 2072797) (lf 1130511268139532302) (lf 2072797) (lf 2072797))) (node (node (lf 9740205138888510980100) (lf 3358987) (lf 127553416003606) (lf 9740205138888510980100)) (node (lf 61026049777679) (lf 1116998271643877440) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535120437257) (lf 9298167915131978907694) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986864231) (lf 1130533261996294212) (lf 7986864231) (lf 7986864231))) (node (node (lf 10035389090457605734408) (lf 3359035) (lf 108863462883376) (lf 10035389090457605734408)) (node (lf 64324987297813) (lf 16107724912) (lf 64324987297813) (lf 64324987297813)) (node (lf 100948774286038799349235726) (lf 8265060184905422045248) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 130307900154029) (lf 8707655911099364409352) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10551816850382935736334) (lf 3178857) (lf 135255903092846) (lf 10551816850382935736334)) (node (lf 12416639157) (lf 15033171984) (lf 12416639157) (lf 12416639157)) (node (lf 134704470204565) (lf 1135043453861691470) (lf 134704470204565) (lf 134704470204565)) (node (lf 1085498367650955440) (lf 129751768203276) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 1089541) (lf 136905708437736) (lf 7674728321559367811092) (lf 1089541)) (node (lf 1044936280432214152) (lf 1008900885470511148) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1663171) (lf 105564659515436) (lf 1663171) (lf 1663171)) (node (lf 15101305041) (lf 792716006044074006) (lf 15101305041) (lf 15101305041))) (node (node (lf 42332338626571) (lf 3408153) (lf 8560081973902582349860) (lf 42332338626571)) (node (lf 8781505959783715651750) (lf 13423370312) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 936859236700815496) (lf 9150449850652492824628) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9076870068535266164902) (lf 16846225512) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14295408787) (lf 3227973) (lf 9076689898154307928120) (lf 14295408787)) (node (lf 134702322458773) (lf 1134993975837704208) (lf 134702322458773) (lf 134702322458773)) (node (lf 44535388905489) (lf 9298167925027583557696) (lf 44535388905489) (lf 44535388905489)) (node (lf 9298240007367613317292) (lf 8707800026287440527368) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 303139) (lf 3252619) (lf 303139) (lf 303139)) (node (lf 1007679) (lf 8855220868584682405918) (lf 1007679) (lf 1007679)) (node (lf 135804116164759) (lf 138552827412566) (lf 135804116164759) (lf 135804116164759)) (node (lf 64329148440629) (lf 82472901722126) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 13221601413) (lf 139104664527037) (lf 6789140491931134230550) (lf 13221601413)) (node (lf 26941055082509) (lf 1116999921649516590) (lf 26941055082509) (lf 26941055082509)) (node (lf 117111747289221) (lf 131952938975276) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990891) (lf 1130512369261789222) (lf 1990891) (lf 1990891))) (node (node (lf 17043571204107) (lf 3326245) (lf 127554355527716) (lf 17043571204107)) (node (lf 11216124835161333678124) (lf 136350381572174) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 44535388872717) (lf 131953475846196) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175145189) (lf 6789032397843495747592) (lf 16175145189) (lf 16175145189))) (node (node (lf 100615985488019) (lf 3457359) (lf 8707800059272789360708) (lf 100615985488019)) (node (lf 93696104730989123407855638) (lf 864790088797028368) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 131955422757064) (lf 116561655005256) (lf 131955422757064) (lf 131955422757064)) (node (lf 62129856946281) (lf 8781289767206029213708) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 15369281669) (lf 86865915133968) (lf 15369281669) (lf 15369281669)) (node (lf 4362575925) (lf 9298023791147809767454) (lf 4362575925) (lf 4362575925)) (node (lf 778315) (lf 1130480481410842632) (lf 778315) (lf 778315)) (node (lf 139104933028021) (lf 6789194530728616263694) (lf 139104933028021) (lf 139104933028021)))) (node (node (node (lf 10134560903) (lf 1729448235124916288) (lf 7231952421693516349462) (lf 10134560903)) (node (lf 130304812884133) (lf 900827140072210486) (lf 130304812884133) (lf 130304812884133)) (node (lf 118210990497927) (lf 9150449847353957941294) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906709733) (lf 1130533260654116912) (lf 15906709733) (lf 15906709733))) (node (node (lf 95668115988618) (lf 3522863) (lf 127554489745446) (lf 95668115988618)) (node (lf 3691421747) (lf 1080987063388209219) (lf 3691421747) (lf 3691421747)) (node (lf 114912724033677) (lf 116560447045686) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 81372987424776) (lf 1941613) (lf 1941613))) (node (node (lf 3825377289) (lf 3391835) (lf 135253218738246) (lf 3825377289)) (node (lf 7010591510958326464662) (lf 1080973869248479248) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8929188018558074372242) (lf 117661435084876) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7584161841) (lf 91268860657676) (lf 7584161841) (lf 7584161841))) (node (node (lf 12282290311) (lf 117653516083216) (lf 12282290311) (lf 12282290311)) (node (lf 2072765) (lf 10603839518) (lf 2072765) (lf 2072765)) (node (lf 1126021967398977738) (lf 828739305504964620) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 66528440148023) (lf 8781532962685419290638) (lf 66528440148023) (lf 66528440148023))))) (node (node (node (node (lf 1335429) (lf 66528440393785) (lf 9002686729286012026900) (lf 1335429)) (node (lf 12416491657) (lf 1080971123556745246) (lf 12416491657) (lf 12416491657)) (node (lf 12953575609) (lf 95669054717996) (lf 12953575609) (lf 12953575609)) (node (lf 6510338079) (lf 1130534357884059662) (lf 6510338079) (lf 6510338079))) (node (node (lf 1138699) (lf 3244301) (lf 135249997512726) (lf 1138699)) (node (lf 97318524510351) (lf 12885450816) (lf 97318524510351) (lf 97318524510351)) (node (lf 12101532530700077006856) (lf 131953073193006) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7986798631) (lf 1130517868967493702) (lf 7986798631) (lf 7986798631))) (node (node (lf 10134659219) (lf 3506491) (lf 8707800048277673082928) (lf 10134659219)) (node (lf 93091568025198314593222676) (lf 16643981379) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1712209) (lf 1008911876090347584) (lf 1712209) (lf 1712209)) (node (lf 139104396091597) (lf 7674674271766769500168) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 86441664369572064459407374) (lf 3309929) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 16711622839) (lf 6420241643651337650206) (lf 16711622839) (lf 16711622839)) (node (lf 1098995421161226388) (lf 123159530176596) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 111830139851395719213236274) (lf 8781713105571002810380) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 4630585349) (lf 136905708339384) (lf 108861583835156) (lf 4630585349)) (node (lf 7181017131) (lf 1116999921515298860) (lf 7181017131) (lf 7181017131)) (node (lf 55531042086981) (lf 112161729380396) (lf 55531042086981) (lf 55531042086981)) (node (lf 843843) (lf 1130512368188047382) (lf 843843) (lf 843843))) (node (node (lf 9887652990688889487364) (lf 3522841) (lf 7305739405685070168100) (lf 9887652990688889487364)) (node (lf 8781505959233624260750) (lf 954875276826345539) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1044949476249731208) (lf 8265042163909842763828) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 13282160193960349040712) (lf 16846340214) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 14295670933) (lf 3227975) (lf 9076734934150581715000) (lf 14295670933)) (node (lf 9002839869819446395028) (lf 900814488306286608) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 62128917192777) (lf 131954281152576) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856700463) (lf 129751499767816) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1368227) (lf 3187075) (lf 1368227) (lf 1368227)) (node (lf 94905178124558540946620442) (lf 6715425577628246376478) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 135804116066455) (lf 9298276029010826690656) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329300565) (lf 6125057700878335901710) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 1105927) (lf 1139548160517701820) (lf 6494001593950499291158) (lf 1105927)) (node (lf 90671650296583557193433100) (lf 819754099167117364) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8412634141899923931268) (lf 9297969756748374245422) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990819) (lf 1130533259983028262) (lf 1990819) (lf 1990819))) (node (node (lf 43433863553039) (lf 3260711) (lf 7231916401692590342182) (lf 43433863553039)) (node (lf 11879702701) (lf 639043) (lf 11879702701) (lf 11879702701)) (node (lf 100344827885064449117683724) (lf 9150449851752004452406) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16712081641) (lf 6051171642093026263048) (lf 16712081641) (lf 16712081641))) (node (node (lf 118208171532423) (lf 3162451) (lf 134153572876356) (lf 118208171532423)) (node (lf 105015777091751) (lf 1116992771199516688) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728595) (lf 123158724870216) (lf 1728595) (lf 1728595)) (node (lf 62129856913489) (lf 6493929530858903093260) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 8412526040113556504708) (lf 95668450738192) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8389107765) (lf 8265042151815214858270) (lf 8389107765) (lf 8389107765)) (node (lf 1007691) (lf 1130511267736879112) (lf 1007691) (lf 1007691)) (node (lf 139104664461525) (lf 8560081961807954444302) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 11208351879) (lf 3219847) (lf 8560117995003019984918) (lf 11208351879)) (node (lf 8707709976289488486564) (lf 1116992774085738550) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 963880284776317062) (lf 8265060175009817395246) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443613413) (lf 1130511270958104632) (lf 16443613413) (lf 16443613413))) (node (node (lf 44531361898509) (lf 3326259) (lf 7231952435987167510576) (lf 44531361898509)) (node (lf 12282405043) (lf 1135030259721961539) (lf 12282405043) (lf 12282405043)) (node (lf 130305886822541) (lf 9150593966940080570422) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727060930605) (lf 7674521149379438624776) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 153935386165256) (lf 3318163) (lf 134154378182736) (lf 153935386165256)) (node (lf 9076653869361651826838) (lf 1080976068271767568) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327135043605) (lf 123158993305676) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107217) (lf 8560081960708442816524) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 127005875364007) (lf 131954482479120) (lf 127005875364007) (lf 127005875364007)) (node (lf 4362592287) (lf 8855401012569777553438) (lf 4362592287) (lf 4362592287)) (node (lf 6241820749) (lf 1130517865075179532) (lf 6241820749) (lf 6241820749)) (node (lf 136905775538391) (lf 114358739402766) (lf 136905775538391) (lf 136905775538391))))) (node (node (node (node (lf 1335431) (lf 8121131113) (lf 7674638249566820237332) (lf 1335431)) (node (lf 15637881009) (lf 10940039198) (lf 15637881009) (lf 15637881009)) (node (lf 869299194305118384) (lf 98967589650476) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101321431) (lf 1130494775867523092) (lf 15101321431) (lf 15101321431))) (node (node (lf 11476770955) (lf 3408145) (lf 6789149506826970382372) (lf 11476770955)) (node (lf 131404458762415) (lf 109956397858883) (lf 131404458762415) (lf 131404458762415)) (node (lf 128107132035271) (lf 7084369478396991160372) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257863) (lf 1130534361642156102) (lf 15638257863) (lf 15638257863))) (node (node (lf 14161207443) (lf 3408193) (lf 130853695766576) (lf 14161207443)) (node (lf 134702322573477) (lf 16913031292) (lf 134702322573477) (lf 134702322573477)) (node (lf 44535523155985) (lf 8855392024062220468288) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104127590573) (lf 9076626821371245559816) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12819095695) (lf 3244397) (lf 12819095695) (lf 12819095695)) (node (lf 16711688377) (lf 774706002561171486) (lf 16711688377) (lf 16711688377)) (node (lf 65426780905495) (lf 9298276022413756923988) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880275) (lf 7674512145478718750734) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 2483200005) (lf 1007731) (lf 130851816718356) (lf 2483200005)) (node (lf 11745452171) (lf 13087637548) (lf 11745452171) (lf 11745452171)) (node (lf 97926681115943859833552900) (lf 116559775957036) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925349) (lf 1130533258909286422) (lf 1925349) (lf 1925349))) (node (node (lf 13758472331) (lf 3473695) (lf 107763145932836) (lf 13758472331)) (node (lf 62125695688749) (lf 1117004870861127756) (lf 62125695688749) (lf 62125695688749)) (node (lf 5167996939) (lf 1008905279020580916) (lf 5167996939) (lf 5167996939)) (node (lf 136905372803303) (lf 1130534364192292972) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 3691175955) (lf 3375437) (lf 134152767569976) (lf 3691175955)) (node (lf 31339772698647) (lf 819750793317302288) (lf 31339772698647) (lf 31339772698647)) (node (lf 101553901350691461298487368) (lf 918844280381472840) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 132507192090799) (lf 8707908112678497615880) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 55528894341157) (lf 3416479) (lf 55528894341157) (lf 55528894341157)) (node (lf 2056381) (lf 819741998834958366) (lf 2056381) (lf 2056381)) (node (lf 1108003719927611542) (lf 136355548954736) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 112434528969722038816768052) (lf 90169483231246) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 4764803079) (lf 8389599297) (lf 6789194535126662774806) (lf 4764803079)) (node (lf 90673421238059478307602444) (lf 1080962877555081268) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 47834058006599) (lf 819750794927980590) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852597349) (lf 828759092217905179) (lf 7852597349) (lf 7852597349))) (node (node (lf 81605370723237347941498886) (lf 3391789) (lf 9076590809066900946982) (lf 81605370723237347941498886)) (node (lf 16174686383) (lf 1080980466318344259) (lf 16174686383) (lf 16174686383)) (node (lf 114912724082885) (lf 109963377180726) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449976939) (lf 7231763262812585050120) (lf 7449976939) (lf 7449976939))) (node (node (lf 963857191810515078) (lf 3490133) (lf 114362497499206) (lf 963857191810515078)) (node (lf 135802102669479) (lf 954868679756480528) (lf 135802102669479) (lf 135802102669479)) (node (lf 5839151123) (lf 963882476215320652) (lf 5839151123) (lf 5839151123)) (node (lf 62129856716849) (lf 8559964867118130970636) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10846928735012479320070) (lf 109964249595920) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12953559213) (lf 8265060166213724373022) (lf 12953559213) (lf 12953559213)) (node (lf 1810635) (lf 1130533257969762312) (lf 1810635) (lf 1810635)) (node (lf 9298276040563618513076) (lf 7305739393590442262542) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 13356032135) (lf 3449251) (lf 7674728322658879438870) (lf 13356032135)) (node (lf 8707709976289488437388) (lf 13087719478) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1646665) (lf 1080959575597367342) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 1130531062167699512) (lf 16443547813) (lf 16443547813))) (node (node (lf 26939175837705) (lf 3473717) (lf 8560118009296671146032) (lf 26939175837705)) (node (lf 16308953267) (lf 15033172035) (lf 16308953267) (lf 16308953267)) (node (lf 8707854109071898132620) (lf 136351656640566) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 110016824881924623630630988) (lf 90169080578056) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 221195) (lf 3473761) (lf 8781713142954398154832) (lf 221195)) (node (lf 3825655861) (lf 136347495546896) (lf 3825655861) (lf 3825655861)) (node (lf 12544308434414017740820) (lf 14227767374) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 132507057856721) (lf 9076626823570268815372) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12416508069) (lf 548880) (lf 12416508069) (lf 12416508069)) (node (lf 12953575607) (lf 123155906297886) (lf 12953575607) (lf 12953575607)) (node (lf 15101305037) (lf 1130537656284774412) (lf 15101305037) (lf 15101305037)) (node (lf 136905775308983) (lf 127552879132686) (lf 136905775308983) (lf 136905775308983))))) (node (node (node (node (lf 1597579) (lf 136905775554793) (lf 101165002326036) (lf 1597579)) (node (lf 1044936280432230564) (lf 864785697394393132) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 614467) (lf 7822284272944942678060) (lf 614467) (lf 614467)) (node (lf 1843297) (lf 16845537300) (lf 1843297) (lf 1843297))) (node (node (lf 13624500363) (lf 3522833) (lf 6789194542823244169252) (lf 13624500363)) (node (lf 105015105872015) (lf 1117002669690388552) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912455598217) (lf 864790089736650804) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911015) (lf 1130533262801600592) (lf 16040911015) (lf 16040911015))) (node (node (lf 3556941843) (lf 3522881) (lf 107764488110136) (lf 3556941843)) (node (lf 101716973625493) (lf 864777994168942608) (lf 101716973625493) (lf 101716973625493)) (node (lf 62128917192783) (lf 9298122889031309770816) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298240007368016167084) (lf 7674737322161552801800) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1843359) (lf 3482023) (lf 1843359) (lf 1843359)) (node (lf 499739) (lf 7084333437505344225310) (lf 499739) (lf 499739)) (node (lf 12618104419007622332438) (lf 9150593984532266614870) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2007157) (lf 6493929531958414721038) (lf 2007157) (lf 2007157)))) (node (node (node (lf 10000343173) (lf 2056427) (lf 9076843000750429503508) (lf 10000343173)) (node (lf 1417261) (lf 95668451000366) (lf 1417261) (lf 1417261)) (node (lf 125908377215173) (lf 9298167914032467279916) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925351) (lf 1130533259848810532) (lf 1925351) (lf 1925351))) (node (node (lf 112711552835717) (lf 3195173) (lf 8560181053094384680996) (lf 112711552835717)) (node (lf 35737416605713) (lf 116559171977294) (lf 35737416605713) (lf 35737416605713)) (node (lf 1053954476615417994) (lf 117659824472116) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16712016103) (lf 1130538762775740532) (lf 16712016103) (lf 16712016103))) (node (node (lf 5838725143) (lf 3490125) (lf 7674737355146901635140) (lf 5838725143)) (node (lf 65424633258023) (lf 1080959575597105168) (lf 65424633258023) (lf 65424633258023)) (node (lf 132505178579145) (lf 1080973869248528456) (lf 132505178579145) (lf 132505178579145)) (node (lf 131957436268718) (lf 6124958620587021942796) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 11611185285) (lf 3383707) (lf 11611185285) (lf 11611185285)) (node (lf 1466539) (lf 100066161770526) (lf 1466539) (lf 1466539)) (node (lf 761939) (lf 137998641618964) (lf 761939) (lf 761939)) (node (lf 139104664576213) (lf 6789149494732342476814) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 2617434119) (lf 8121098337) (lf 8560081966206000955414) (lf 2617434119)) (node (lf 130303739125901) (lf 12080930868) (lf 130303739125901) (lf 130303739125901)) (node (lf 98531217785703672605851654) (lf 100067235512366) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693605) (lf 1130512369932877872) (lf 7315693605) (lf 7315693605))) (node (node (lf 96217938911367) (lf 3359023) (lf 8707745999584586399782) (lf 96217938911367)) (node (lf 132504104607917) (lf 14228414548) (lf 132504104607917) (lf 132504104607917)) (node (lf 112713566560397) (lf 963870381587415094) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726059) (lf 9076437670186895654920) (lf 15906726059) (lf 15906726059))) (node (node (lf 7896026205551422750854) (lf 3424599) (lf 127556637229126) (lf 7896026205551422750854)) (node (lf 135801968418967) (lf 12885426192) (lf 135801968418967) (lf 135801968418967)) (node (lf 14295916691) (lf 8265096220299510841420) (lf 14295916691) (lf 14295916691)) (node (lf 7584194641) (lf 6789140486433576091660) (lf 7584194641) (lf 7584194641))) (node (node (lf 88859811120685952352403462) (lf 10939383824) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1548469) (lf 1008893184392675358) (lf 1548469) (lf 1548469)) (node (lf 2056415) (lf 1130485979237498892) (lf 2056415) (lf 2056415)) (node (lf 9298276040562678857908) (lf 8707691943194918322190) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 4899020807) (lf 3178761) (lf 114359276273686) (lf 4899020807)) (node (lf 26941189316623) (lf 1008911880586788928) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729796874311) (lf 116559910174766) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449944167) (lf 1130512371275055172) (lf 7449944167) (lf 7449944167))) (node (node (lf 10035244958226898321416) (lf 3408183) (lf 107763951239216) (lf 10035244958226898321416)) (node (lf 31339638579237) (lf 1117024662070427760) (lf 31339638579237) (lf 31339638579237)) (node (lf 44535523106831) (lf 9150485886046581620800) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507057873101) (lf 7305703361494888349704) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1548429) (lf 3162467) (lf 135255500439656) (lf 1548429)) (node (lf 4362543157) (lf 14227767312) (lf 4362543157) (lf 4362543157)) (node (lf 134704470319253) (lf 14362001486) (lf 134704470319253) (lf 134704470319253)) (node (lf 1085498367919587536) (lf 114358605185036) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 11879637129) (lf 810737553727979550) (lf 11879637129) (lf 11879637129)) (node (lf 12819292319) (lf 9298275992726942973982) (lf 12819292319) (lf 12819292319)) (node (lf 16980353237) (lf 792711607997562894) (lf 16980353237) (lf 16980353237)) (node (lf 1117028513516142774) (lf 8707908115977032499214) (lf 1117028513516142774) (lf 1117028513516142774)))))))
set_option maxRecDepth 524288 in
private def p38101 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd640ac431186360c441e2527f835249fa37dc6d70df54bc60c880e2a5df10741a0868d25a24b269648930a5db13bc22744ed89da137c2f352dd8cd64b722d1c5a30bcd4bae0c8910ea5d309e407252e78332038a972c28f04b6026c11e43618f2a0f121aec35d06c20f124d5c913135526064d889810c654b8e2c383230fb54b860d4805524ff1a3c93f52df8db61c8296ec4930da94b6e20d802f08694b662c9833302b54b5e3c887fea5ab08e41e252d383521a3c1a081dca5a306a434881dc9113222404952cf936e25cc31152cd84fe076a965c9312592076a4c8c7590d59098e4c888d284b3098c12c83c4a59325bc46852c78bba13c2962c26509de030a961c6550d614b0634d8807257f191c3a152bd8d62117c95dd261130d16e614081da8b6f16dc2ed85b8a3bf01dc8ef52b98ab616d295bc7910cea19424bfc42312fd1f7e1a087de9323244c4c886ac8d1b1a342cb8460a56b065494c488392de220a1b7c6a100d611ca1b6c36d07720dba959c03d1009494e0d392528fbf06a43ef52b183520ce40ee926b0d654abe06992ad919a224e4d38892982b00340048154900700240ab47df8d0a017c0ee47d98f222084401446d884a11b2198c07108e10cbe19883b3065d05761e583c7079230520acc15d002a0562393c7df0c721f62391c7270c6e1c8a955c9bb11b3267c46c4d1b8f561eb468d48dd92422372954c6830d614a9e115828aa54b19e40e752a38afa179a950c6db0e794a7e3c887d6a53b1e4433a87d6869b0d4c1a683c4a5370ff41b35299821e055a94ac52325294a5e40e8ff6a52b033c3978ff0a527244c4c841b9834e00cc12681b8a523043c098528f825e0cb2946c6db0e49443e04a80e0900b0254061480190021904402510da21e44443a3910ca4cb0ebc93289b2a51706bc0f9c6a303e513561fc84d4a513108c2fa85f708a524064d68900a50f19043ee52858aba1e724d1c9b113454a0e04a80e2a45b48b48895281836208cc012527f8672077293ec0170ca149ee348845f883a117a93cd189103644e293bc41d00c6118293ac8c3134b26744d2527385de0f12407c80f226149c60d7869f0ca149be39f887e9ecf3d9c07d90e2917f021c45f89b1110123b64d388eca4db1abc0ed926b8e7e261a934c9af11d1252e930894aa4430054910526784620a924a9c9ad12a535ee328883d0f2e179a5c0cd9d170214846bd5265937e241a931c41b086549864d7892ca4bf069c0dc525d80ce023292dc6930da9495641e9254a4b3106c32c84850865495e44788c0a4ab1e4c2f352538606196c01b81baa4a31f4c426524f896617ac266524d8a56040a925c5fd087213ca924c17307e604f40c5524782e60fd4068818ca48b1b3429f8788a4871f3c3df865089ab08c416882aa899f133c2e084d4a48320ec2ff87c510a148fe3098173027e062491ec59d247721dc45a52399b5a214c6d852379a5236b442d8db2909f180c42752359076213442787910cde1942002c2d90f01000e0028003098e02c2437c04b089921b6003886f10d948ce37084bea463026426d80c288eb01d423a522f92ea22a64d688a888eb10942d786a108e948b687a8815223148ae335844aa4531d4433f86b28b0315ec2c085e6a44f1a8c41752258cfe1d3435952238322055c910c01b01c5487e2fd81a4a43b0bdc1e2521b85de0da290bc191242e038290cc04b0261485e00d8156a42b26bc4c352139ffa3fdc40a8fdaa423108c0d6804d0049483e2ad85e6a41b16942f3520b9c1e179a904c49123e5481e33c804d089d24a64b78928a40b06440aa801b01c1480e4d888bea403064407351ff892e47f634b91f2a3f704441e251e580920c9c09848c78322479243ac875118d47e604e80e2a3ef179c1db818288df109423751f5a39a12aa8f9c42508e147c634e86a5054d477e21291dea3df06fc01251ed8036057a8f5cc4910aa312a8ebc3f9082d22c68eb88b0a3d3141c8f3c879116d479607191e3803605528f0c6db0e75477e3528470a3bb06bc0f951db822a05528ecc10f02a9250e4a191d7937e25c28eac12d024e00928e9c231055547462fe858aa39f1a848e6c42508e9472e21286a508e947260d786a503e5223e4d3888e932f26fc4a148fb934e265a43ec87d11f527064d389c092bf17e41f0895b9076213a492c9b11249251e4df895a90f321e44a348d7936e235a43bc87712bd471e16a8416918b24a44b788c4a38b0f5c61451c38da612ba8e0c3970da620ba8c7c925136226224cac633231e26528dfc6db0e3d46f647a89ad137146ee11882a6a3731a5436a51b784621c640e0826ea36b1904323873aa36718d431b873aa3631a6c3ff51af86e20efc15751ad836206cc1e24c29846209ca5b3c8c9135e248a597cb2f16ce0afc61451ab80da038a8cdc3eb2335227643c889b020521ee43d889ca35306f41ee826ca34f0c348d2c91711e726dc47951a3884e10a42f351a18aa216728cfc2ef233b08c41ee83c4965f0b041628b2ea3370b9c1a3497f8cea11423a0c8bd0e7f26bc46440e98e7e18fc3a040e781ce004c074491f90fa247a473c87d11cd21ae435897f0c65238e4cf88e291bf26fc46f51998ab616324dac9b71369465e03280e2a32b24548c9c9bf116122e64bd88b8a3230f74137518f935e25fa8c6c4b909e1) (ReplayFast.packedGroup 6 0x19c92e800d02b60ccc0ab8185004e26b401e90c50432081c05880d709fe3eda06bcfb51ec2428c84d80f51eb902c6013820704324974033800d02b60ccc05889ad007e00f486280d724f63d6c7d740d79f6a3d84077862e8163019c01389ad24ba00f4021800d218a055c0ad81850666035c0338219040e02c428e84ff1ec2426c8518f5d8122016c13f92b681af3ed423c8fb2816302c407a80ef1eb902c606b84792142426434880d8804f497401e8043004e003403390c502b60ccc92d935101623ee47da8f3d1f661a0c9588923124a1cfc4c492d126163ebc3b481ff1f6102c69a890c500ce4974021803d001a056c199925b016213fc93d8f5b96c2131e07a80ef1eba07fc7ad40b1804e42fc7b090b501de024426392b1124e223c058535180ce11ba99ed18f26154cbe935930aa4b711bc92d90bf090a42d2860c6af2616195485a92ed21814c9e341845ea643016c99053198d0a076a985c6590d5d4ab640686ac8a771a0c3b4845f129614ea06cc05b04fe076c95680d8a4f749ec977d2c925a14b2e165926903ad4ade06992ad03ad035e7da8f610122426c851827f00b618bc06b810f1126056c466833303ad4ac62639258a4db20c43c8882ea4b711fc23c90b8a4a34d4c7db90a5213a493e348827f11a7234c93d52178cae206c35a52058ce2113a317d0a31f6a426c8098f61035209fc02d80310122035c4488893119a075c0ed83330c5e056c084886ca36f4d5c348827f11a5466e8da87fc937f46cc92d49b78d264782499d0bd08fe431a469c93311a6076a4d8d0bd08f242da4d7c6a508e526b634b84729357468c99349a98d0a4ac24d3c68524d910ce20d843293431a1498c499f8d0a4cba4cec6892595264e0369204930b01b490b48c780da231a4c1c83f0bcd25ee211935092f301cc99e496f8e964c2a4b6c423256d25ae03192ee8d1b1074346496980c626aa407c80d101d259e41d925092cb144c927418782e6061a0c6c1730319211641a88448377069c0dd4437883610da4abc3752335063e0b9818e831705cc0c5418982e606220efc1a903bd075e0d481d688c3107423041db8352076a0ecc1a903b1248616791b688c7107423148bb924222ea457c921115d227e490889e90d325ec434494f92f625e249fc97b12ad244e4bd893e915b25ec45642ed92260bb2439c91310e521c64b78870926325bc498493d933e24f249ac99f1269226e4cf889a91eb26b447a48ef936e23ba445c9b71115221e4db8886911326dc4444939936e24e2484c9bf121104364df810c812726fc04948fd937e23f21e9c99d07a525364ce89a89223269c4a6488d936222322acc9af0ab1001e4d780068f1f26843c746d993261b62319c9850c65243e4c186328ba325b42e8490d92d21742485c96b0ba124264b285d091df259c2e84559929e15621e9c91107a50ebe48783ae9147242c1d748a1921a0eba445c909075d0bb647782ec821b2284086488791460432049c887012521a64458092800f21a4003487190e2001a439c873000d4d66323871ea6af1a4403184ff08bd4d5634e846ca5a3018c968436f884a0dba198c42506614a960d692a4a50b20f494241b98cbe06e293dc06324f548ce2139232909f20ec42752478c2a491a437c42310dd48ae211922a8f3b20f43ce423d836208f225fc427097d073e0d681ce889b108c22644538846114a372c83f0dc9213641d884c909720ec425484990762122239c42508e50bee0d982fa8acf10a42b3485190762142227c423089d112e211844aa5cb06c497251c980ee4722903c423240d4d4e02e80631f5d4d46273844ea69f0efc1dd8368a69b05449a5c1e101cd4cb62ad85b084ef1d1439d41dd8d0a06a499681dc84e309c41da8276a69312548f9534780d602329a2c06b23e509ae13583c4a6871a748f953418db61c7299fc185034948561b1819302a9232634188c9242a4aa2976c67125d9467e1fe919ea67b043c99e52d983220382469c91311a524b620081a4919306a420e88c9125a077496c8460a67b0d940ad533b807e49721a4c349078910ce01a80ad08654ce6032808ca66f002c072526d83520a043a8926ca66b49ac35753338f22201a998c7e110514cbe40a927f265b49ac358522380ce488a995d2bb0d5d4ca625791f292a326dc4a852e390424b8a993d2550bce045c2b352a38226179a2c1c583254510d620d8434a64b06a40ee52f383521a1497952e58dbe4b92980c3e107894b2e0d49301050e4b2a991c0eb010d07ce03981af06ca07ca2dcc1a90b714c8634292cca63f02642f3531d80e2473298dc6590cfe1d4435753198ece1aca98bc0f7010d4b3e9678950a62b195c40b92a8a5c71e4433a92e2a6271b742f3531184be0f12949c0772395221644292930d5d4c3e9498884a61b19543ae86ae8b4716a42d1499b934e266a985c24b0cba132437d530988ee023297cc1a925f14c1e0c88156920f26fc48383aea5bb1a5c96e52cd83524b32982c7910ff94c0e33386db0eda1c82980c6890a06117a4d5c33725a111c62128697093611c23f5c7eb1356234a2c8c7f706d9163e2c785d50b214bfe01f808ca5fb0f5c13644518846114297dc5e10bba16c297cc1db059649a693488c8a5ef0ed415252f5807a02328f6d1ed01c14bce19b81dca5db108c02392ec8637)) (q (ReplayFast.packedGroup 6 0xa9a473c8e712914dbe3509344a6db12fc2f3536b937624f42685369a40e09c40259204a49b19bc3eb86470e3941460f082a49df301d42374eed815a032c15a818d249a3bae44d88b680a7014c776806300c23baa776c0531df2017c776405380a6015402b9050a6cf043c90853658d22076a980c7db0faa0bbc980536382220bea9b0c8090c55410e0379042a3db064403691ec91430a2c47188a0a6bf01c49a1415f8322057a5b1c56f16c52c862c9833316414d76478830ca6b7191c3ed5357920e4d4e46a8254a4df19e49375351878a4cf63ca82faa65f011c226532b8ece4c2a991c5ab23994bce32d90a6a5e319e40268452a5d3026491952d9847a0f12263c745098d4af60898566a12f191c31b87da8cff196c33f8751212e429a958c02900a24c8a937c04d08a14966014867f01f21d3c442c885010d42a633f874f09fa42a2928c06d25e1493e335849d12f53ece0258fb292f7011c4bd490b89a224f448545b98d1616e28d7c305235d472e03a91fca36f199493150ad8d2e42b2857c68b005203ac85751af8cc606ea8cdc4b90dc9430e177836aa18301b448850bf80da4b62858c19100da4a0a857c287010e49bc0ed50ad892e0cc2855c76908fe1aba854d32b08bd429e019824724bd428e01c83030375428602f8337264942763b386aca1370bbc1fe836aa133174c2da5097a4062624357453b89fe14ea84ac92b10ea06ea826c04101192316332925f118a10d2824d2bb08c1411e1dd827288e301ac2385045803604c2497c499011900c6342803089f723fc1a344f589ea175c27d48d38d22018c14084fd11a5244634880630e7e4ba40ed45398d0611fc22f892f24c224444c38538a0870a8c34f91dc9f6f428482546b3a67a1aca7dac3ff06d53d7640385650f32046a69dc6831312261c492926124b2145c22f40278f721942001cfb70006081c0018203004d097e12f8cdf8dbe337a5e6c3f7082d009e69d80271f6a017486284ff08ee2f347ae501585de0ca269dcd3b2179404e11c86509f73101499f4fb583fe000a7b0c58708a53d768528f5d218d3d7e341865925793d7634190c29a7b18fc38e4d3b800601a48e54cfb8dc6337e04b823c99a71a6c8cd4cad8b1204c25c0c61f0a6a2e02262c4c524b12f36863881d21612d9e2fb862896c32f7409e8cde924f17e4424488f80ce4a62231c69d2399035602f92f28007009c23b80030936086484e90c51f6e429406a90bc8007000c86340d98bea162a06ac05b236d000e7db90c5004e000c23b80d908c6009c23b90c5214a035499040d988ee125406c909c88c7426c27f925081b31a1485290b700634c843b4932e8007431c7db8003004e431484e821501b242c402c8477066e00c485b40d9842a11dc24a90b100b24bcc06ac8d112624d5c85e40039f6e412c01380d5094a03540018027218e4274044808b08ee431423190bd09fe4d5c93d92610666261c0ad801b258a432432a875b0d5d03560018215004e02240458477092a42c486290c7213a016c34290b70cb200c4199837d02b61ac400d810f1312035480a89250072496206ac4c1098a030c13290c88063196440e81dc8007009c862800308ee42f484e8f6300b6024407784ff26ae49ec4978333112605640c280d48007009c04490c5092a42dc001810f02b60ccc84e8f63218e016c34286b316ce4c92001c41b213a40547b190c70352016c01880ef01221acc4918927000e223c00140279f6e431406c802700d226bc0ff90bd09fe2d8485241298252046a5a6c65710361ac2359c0352561131e40e862a804f3edc26380d9004e43145a686b296c7198421a46b384361acc27f904516c642545b0c0f516c12d8e02e924f1f72427a359c21b1eba412484d90a3215e016407a86b2969b08642634b21a64a4b24230496b82821182499c73f2649131e7db8faf01b2009c86284c7126613fc85e49339266016410f8b6101ea429c85190950d06267493d935712d642a41999261215a261c34d87d92156195c3b286ae8a7314e435784c1235d24ce82484ff2131131e7d780d9004e431410a904300b2131c27f8fb5217e426c857868525e60cdc39f8987126603bc29190c11ec124ce5b18b4d027e0db4590869b07fe0d9c0cd82f70c321ff45b288090a3e18aa263c21501b2009c8628b61098e34ec0a0813f19a624cc1ff836703360bbc30c8cad1a7a14d469f82e119f605e41bf8f5f24f6425a499cbcd028205e47af927b1266425a7afd0af02c6404a263c0ef098e3d847dc8f5ea08708548629049209a410c82384ff26ae49ec930898706fa1d9431552cb87620dc2359c3370d654ade02190118cd6113a499c16320211ace851827f0ed6102c96544638d0a1a4485f40d9a18a118c06c8fb688c701a44d782071265036686280d91f5e086c49940d9a18a009c35989330432429407a904b00b242c485e84ff213a1a444b480d911a224c409f84628d671acc92dc043268d411602e9045208546be329844ea1871da422f92bb0c5542862cb90caa133410c02d9049208b493c8224fb9866e49ea4d8c5db0c511ad634a881f26091ace4d8806b135a42dc24290c68c571ad431586b29f6b140427f90c29f67161c4bf4faf80d611ba4d4c81513513d7603589ac9eb712ec050462f87fa46ba06bc3bf06e102c643888d0804f) (q (ReplayFast.packedGroup 6 0xa2c4708951136a15c493c842b1ade14fc2784fb585de3ed2a59caf915ea52a4a5954b98f3e1f3442285f11b1d52c6287853f296152de57a8af929520b4c38082310ca21a8c6c082a9054e18440628401031a2fdaa5ac1bd044d52ce3c0877f05a6143c29f8c41296335bc6c080ad0dea12cc9b554af87ba0b4c0e5823104dd52b616b8780a9572be457a82b105721e0464494a98e6e1ce432854a795f22bd41ca882f0fe61fdc3288cf306f61034a4e82b10572310464487010e6e1e029fcc60527f13bb61fa8eec9a7711e469d525989164962a4cc2d7293151b623f946c8a7703d429d544d8d0a5132a4dc5e90ae909061e68240a15311fc85450ab8d0642aa018c485006142be02d90ae9ebf11ec7af54438f9a510a9fac67527e95256300949aa9170b4ca4a54778c164682a37c65728dd2cce15c8b32a80f144ca0354238c26508a9c4c3dd27114c1e0369306918b00ec46252c5808e4b12966c05b259904360ba810c8ab310842ac46d990721b623c7c8370f1d221e0ba888690d305dc434409382ee024a444c17711110bb60d582eca76f0f84a45536580c64d925b1c03916c54c8e34e9322a4f30f449db468d80c21a3289bd279101a205489b54738ce651da18cc31928e53d8633a8f60a7b30f6c9ec53ed8c0e4fb295bc4a1256d26be03b89aea54b013495254a5a40e4bb4136412d825a060aa21c2ef025e510aa51c1e1253552863f887f52841527e2fb85410c5152761e482bf08194fd6225860527e9526e09787cd0b1952660f1821f043a1db403282a8a92f5254328883d05e64672a4ac1e50e7246eaa49cdf10bcd48f691e818aa92306347758104a91f184c09f818aa0a30ff4828548d896617bc2e8548b8f8e212aa44c3bf076606f4137548787760ec416e871304e552163d5830aa90714b408154818206225444b919312724ddc0c6547f80de4a2aa3ec71b109d51ee30f81a4a8f3165447743a987520fac2068335866a0a22a3bc04504d2073aa3ac61523d20622a39c11126794c6602a93189ec3012c7b04bbd827e05045de54718db65102a37c681101a1ac2a36c063215151ae00491f2a8d310e42575335a66a076aa33c33703b95196272871ca36f19948db54638d361d0a4cec0631339518601d866524bd517e0379282a4fb006493e545d8eda26da851c665214525ae39f926112d64b42a2dc65924c5516613c8742a86f1244a1b5457892222362729206815f223405754558ef2199c390545388aa12aaa28c74124bd46de01d91b7125621d492f48bf8cca00ec45f925e85330a64073544f80aa021a359c4850d65513632a86aea8972e1ca24cb5f10c62e2aa23c40d285b236448d453b88fe14ea979d2f3285a0b225eecba3019e2f7253cc40b14f150d63388043093e50d2a22c49526bd495e3dc879c967f1ee44264b2b96562ccc59682b716b52cce15982bb16652cae5958b3f05822ce2059d2570165510e1c4832ca8170124a0554418d3a1ceaa1ec671287950fe3238724a87b139496f543b80ae1182a1cc6db24e150de338943589ca113aa19c7c5109950c631f8724a85f1dcc2a3488580ae1d7432a84830d0622124ccc4c90912498a494c9991252498aa16d20311d550ae9878086a8530a043458055059249a40ed54278da212a2a12c49509260882a11c13f0311259e2ff83e112cd508637f870b0ca1507e21484250b655076338866f0b11506e30d87f702a216d2a0cc3e70c0e4fb44ad87b92809505e36687f308ca1ce40f286a6a82b240448c5413907e1b842f35411836206bc152540f8292053c012518d8a7e1c3c301855b08724fdc2c4918d248550362ad858aa8170c9c1565409846e0aaaa03c5eb2759501638486fd0ca1500e3e087d10ca150063058d20a7ff190431a87daa7fb12bc253869723994fee44f897ca7f3060c7d984f4a7ef1ae423284a4a7eb19d47d9845127e302f40c142578bc217742da425384ae0e74129514585ae4fc2792d1451e4a11f48ac52df8ede4b7a786c479090e3c329f9c6010f8a4fb29f8c1e105514fbe36e84bea7db0f9c42653eb8aa215d29f4d2e90bcd4dae2f9936b276d4ece30393b2a7cf0f2415993e4855b19dc0e742a9855a0eec15453e5845609529f1c70f09e14f869ee821ca7bf07841b653dd8cda073a9b8c22926e14f6e49e88b6a7b317e44ad53d791be0a229eac8551aa94f4e2b1811aa7a30f6c4ad53cf8baa16d29e6c5e50789239e14588e70a154d6e337935b0e414f2e08993c98f2e159a9e3c79926c54f169df828aa78720d46aa53c1911623fc1a153bf917223929dec1e1054d4eee33b867310a14ee611582b704a94ede37a93b58be621129d9c3e712b54eae46b88f3275509061d4824106154ec61d1830ca75f1b3c11353ad896613429d5c25507520c329d4c7c710994e9e2e28574a74b21c448753a38e1a1c04328539187ca4e429d0c2ef06594e7e2ee84f6a73b10ac279539b8ce211420f3c1e706cd4e661f293978bf221329cac4b30995063e1f98613028a1f9c0c783472727240445a53918bf24e0a9c7c675089d4e362af811aa7171854068818ea71306f419553878ab616ca9c2c4b30a154e0e388895aa70301d48ec537fa3ce142a9bec69b0ff94dee350846ca37b46f41865379877609ba9bbc5c709a14dd60a08346a6e723d4186537183a2) (ReplayFast.packedGroup 6 0x4de420b531190760f7430393ed27660c8c1899311030557161918182ab870fe4168841683930f740e49598ab83190c324873aab7f1a5441555938e221e02831d06311694186ac98d2920c2103c83095bf07760ee41ee95c08f3b15843f787bd0f3957060de95a2ab7f10448305523819a548a78fc47b1e3d56f61778366ab5b02140b75063915205ba830d5931a520e44ad64f09a0c6210c8304f079e12210c78355adab2634a4ad683dd082d3d067698f4101f23f2aaddced31d8a03bc78055b980ce0552adbc13d06fa56d67e3899320ad22ae44d88aaab670f142f280a0ab63002c070487b90f6239218ac315078956be1ee81c902560ca2ad6c2db05ba48daad5c06702b556a601e826cab4f00340ad55a583de0a9aad1c32902f246a2ad0cf6d1e0603ac7e6559fa22e444c3a39114ab3b11dc358559b844e087c034928aab271014ac941e7829a079aac9d593246d52be38694aeab3302ec13655978fee05441b55593ab2636caacac13d068d353603d808504421b446a6559385ba06f41ee82fd02fa533c1ca86cf2a82089c034808d017600fc8d483bf06515646060957aaa7f54fc6a554e58c025392ac7cd812b1b033cac5c51d0209560e17781cb233e20f4ac1555987fa08c41ee81bd070e078413791bb0eda087a93ac0cd0c2a52426d4cda92ab11ede93a87b6a9570deca55558982fa561e0428d4eab0b0f84aab558385de467c1fe883f29895606394877eaaff52a40f282a6aa6f54dc127557d8d36201aabdc1bd2af30b7413855778f8e4fb2abac0a3015a060c3028d6caae71c4c13855718a4655bea73956d819a2272a40c52d0bde5202ab5d49d2ad350b49f355678e224ecaab2d1930196545c2e4818caac7468c91a556183860ca2aafc1b5065555764308dacaab709b41148288aab336bc4308daaaaaf1c3c427555587de539aaa9c6d3106155462ea85e109f1553e3678780aa9b06cca8d539f8ba64e7aaa5c3b90651552641f82350789072e1ee81cb0f960caaa8bc1732326237ca8b8906aa8f1bbc1158250aa230304a88489d913a22daaa2c10311b721ec46d55438a3a115c28355418d9e0b740de821eaa7f149c6b5553d845209baa9dc3f503194676178919caa43037ca904d239a46214c692553982564fc2a9bc1b50651532e06583f5299554d6887800910094fa60c080c127d154ce3ea832caa6304940958024aa5f185492444f5887213d2947c3df251d54b62f986f529c154ae36d826eaa5306f41975527887653a2a92c3bf076a404aa91c5230209548606e8024aa3f12b427284aa99d333a409f8bb88f3b0bcc3ce4c2d8dde30b2a8ed4e92a1e114aa8dc2f10049546692383f52789545615a822b07a217cc37a80ad29b6236c4899514aa2f0a2419e8186aa2b537c68755139272225aa88c6050305543ea74800900864734256550d90f62472a85c4b9097608f2a84c047095d404e8d690130789541e1f780cd2921541615c82bf181553e61f694f8aa0701c425555018da21e02a7fc6d10f1153f60de8220a9f71b343c354f987d6316aa7bc2f3078953d62118425094953ce47d88c0a9e353c463a80cd174953c606580cf17bd53be8ca840ca9db011c22954eb8036056a3cbc7970ca153a625784a500d64732a73c0cd0c2a06326d4c85710b636a2a72c12f0305538e06785170209538605694df8a2e4eb2a6ec55d0b11536e37a94b6a9b302b408154d7846a466aa6ac7412649534636882d70f05532e309818ca9670f8c0608272a963032ca44c13d030d26f648a840c82fb05f46624407836a087a0bec4071b6634a442b92371b621b341ca817d137a20c27bac3ff078926f66d985d9137a310437386cd07961e7c3e594b9296226ec46c86051ade1c9405686db27ce1e1c16b8c88937b1b34a6888310dce1b341e58af915ea1ef4a5c93a3137a247c7ba840d06f633cc16e81bd03d2087a7bac2b1057232240de94ca82fb36cc20392371a52215c6d883951b6218141ef8d6f2912310437a80ad29663dd41bd8cf305de05f41964f7583023dd2a59c6cd07961e7c3e587bd297252cc4dd8c8911b24f9aa44c3df02fa0b740de94890651534e45d948ca9a30fb41f58c89233e33ca203cdb31a52101ca67c8571b6153360a286130315532e0f2821ea98f04bca6354c9838a089aa63c4390b1d5316328840903de0da2a53c1c50ca1101e6d98d29246e0e5420394a6937320fc36f83c488131fc43fa8650880f1b9c36683cb15f22bd4418882f297226ec46c89b9074a0fb4204840707d6322487a8cf305a652846208d6f296f02b412a49b987961b9c3668831297226f448f89bb11b2226c4dc89531366464c3e68d8f0be21ef43e5879f105e2be457a94b718825274a5894c519124f9c0568d6f29420dec67954c58d9a2be457a94a905ae1e1aa5bc6cd15f22bd41ee87010ca21a843f98da10aa252dc2ba85711912047421582b90306129425580a30a1e530e03d8106a94f0e5436694a71061530616b8788a97f244c46d54bb836a0b9419554ada95252b2a55c2ef19e5529e6948395297a1b341e58af915ea1e7c3e687cb0f7a363ca5594b319120fb4a5f8c41045652c43bf87290d361944a5d85511b02368406794a70516237c48a54bf87ba0b740de8271291205e419454bd8d9a20baa5dc22b0be21ca43708d81019e)))) (q (q (ReplayFast.packedGroup 6 0xaa2a5dc2ef0f961ef4a6252d5907e4b5294dc29b253552e62ad85fd087216220a6c63f0e3d051e0a68147004952ae0be83d523ad52061f994e6a41f20f4a7b4da987c24ea2691cda91a46349a66fc5fd241d17362e68db282fb52ac0d2948120c20f8441d817d29720bbc1ff8cdf07893d06add8f4101d603cc7b54cdf8c0e0f849d993ed19be5712a5ccc892bce57b4a5594810c0e0f840be837327664fb437383230306028cab58d28a9570e440be54a78c0a0f7ca9c54819b6652040ce85cd072a05f2a40c17d072206929bac7e726e950b62b185e6a7cf0f7c0959560a7af57ac6c04fdf8de23f7a955c6d301194a3e45a88a902d93f7e05694809eeb1e7c08e93ea9ad70ffcacb4bf58f9a4a3a576c7cd067f180419f4ae78f3e557a44cd3db29bd06ae1948677065905f683081ab07be05f49d993ed0dce1f1c6948c89188236c41f68383293a245c46b93e7015a35bcaab955c85db50b412a417da0c206ac43d82fd19120bb46d98d2902fa562491b8d4f07da0f2c44c840d1236226cac74899870655d46d846f38d9e20a2176c1ab1b660bb42e6d4cf1a510bb63cf9061035621ec6448c4104561bcc30282fd02fa353c69483ed1b660f4441a958915ee2bcc1ef87cd1b1e17c45738183023a3604067958d112a225c44c88df12a226d4454828b0af215d442281710dae1ccc32e85cd0aa615541bd890705da18ca573c1ab05fa05f46a78c891a520fb4830887b188236cc1e8822b2b123604ac688971136235c48d8ae729565272573c3df014605e4a9b41e787fe079a536c2ef1ee926e63cf933090f75414afe8c628de74aac6d94407845657aa129c51729b106ae0ce8bf720c2322412995e303564fb43e087c7276619bc303896710760f7c0ce8c41080e46b437982ef2602337c36f823d0306004c00f865103d256f41b487fb25311bceaef822b1b62032c6d78cf3116e22d409e837d1136238c454828b1b5a05b408e818301461d4c081440781960fdc6d88cf3082256da129c3df033a32240d593ed0f821f1c8309557188257a45fb83f704560ad4aef93b3019636bc45988b711ae238c14481d10822032c15a86e7080e56dc5368a6b04a63362203c6e715da2bac6b58253a80a02b435d840704a51bae097928f065e0bcca5341ab9b6606745fb83df033a21ec0d58c892bbe4184620822b056a0f4441a817317ea105c6d686eb1166235c44594bb2a8d1bae0658daf030e0bbc099832b03ea56f219fc12f233106ae0ce8bf720c2067443d8c411912561c6d995df20c231043cf83df03560cfc45989b51b5a0f4437794b924710cfe1e880cb04560ad40c681871b5a16f409986ef2b7a21140e893d7136506ae62083d1106a032caef822b056a05cc6d78cf3116622dc09e83351116238c17281ab05d60a2419f86eb0cde26e438f46eb856a08acaef828b05121a2c37589931fbe1bbc6d646eba0e241d437786f30dd648e440f8ae71302202483789890d59561e6d98bf5833a577c1fb8daf019608ac15a8173106a0f44679813d066a1044ada49bb91720eba43dc19d17ee26ec37395e710f60f7c5fa82e1082e0ee41f483f7065606d4644822b1b5e22cc46b825107a236caabac6cf106126ee0ce8bf707be0674af389bb191208acaef80cb05c2105c1fb8daf116e226c471828b0e521e043c286d10a1e561c0824d5f815a1bd412949bb856a322243dc19d17ee0f7c0ce8c8920c221ec37395e704560ad4aef879f019626ec05180ad29ca0b8420b83f71b5e22cc45b89b511c60a240e88d5f0c0a060ca05812b043e0874368808d00ca3f326afcd5f1ada17c41e888449377032c11582b52bbe36cc1e8825511aa23648c989bb031a54d62de8844aa1710b42b885cb099553c610f822700d247729fcc7870d3620ba6a6d50b078921ee1ef887b014606748308bf52bce02b46a68bd70c0a060ca0580e729e20b847e8cfd1049a3ec26a6c2e11912032c43d95e704562fd41ef819d2bbe028c830841707ee36bc45b88e305120a2c0e887290f0a143c9fc889b2aea0414a058d4ca7f3032caef822b1b5e22dc471828903a21e7c1e892ab2aca181444a81832816087403d81049b5f52c46794bf5abfe322243dc2e119120f7c0ce841707720fdc43d8db320c231041e88bf720c21e7c5fa95df188208ac15a83df0196559444a88d50206093c28781b50f120ca4368817927f12fd6620822b056a4aac5fa8cf11b5e032c1be8f692a6a3f1a955d2ab1add21eeaef90612bfe310411586cf0f121e04287872929e221eaaffd061056a3102489c91309a157f615c82b5184157ee0659480a74b07441b451bf8ce646fa0eac1d503a64e92afcc06d02a957de30d819aabeb1b3441855f3906a36caaf8d55d1a5157be2998106a5570f4493c92ab29b557b61f88cf2abd71cbca8c55e985c2105aab2d56519e5579e8308c40abcb1a8c3ff55e3857a0ad461e55e18d9e1e2219ac8b3116e222c4718334abbf0fd45fb5061a0c24fb483095e10f8e577caaed55d1b615786ad18d28abbf559c83055dd8a2e576e0678102abb313442e58574abaf1f9caeac551247b184c91e55d384620b3c137487b820621ec14555d1863e060aae7c3f32921573603280690549572e1938182ab9303ac77e55a387ba0b6c1c88417037a0e4416d83dd07720eecad155c78e22) (q (ReplayFast.packedGroup 6 0x22cc45b88d511e2222c47193b904a20c3441b8839051202a405281b7023e07527f0c3e72c6e0ac416a8c411b5a32245fb822b01964f5a46dc8db04a935a69f683e72c7e50cc6b495ed0f3e05f46208cc51b5a32245fb8cf31b1e0b0c1e6822b05ce0ddc091956526b93f7e45988f3061936ae00590449ad30f9ca1983972c7e4ecc9f6866f07ee59541588c4115f236b46448bf71b1e577c0658fdf1ade1c0c6b44d6d82ce4faa6b4c83b235a1024642802699e302ec0c14cc3833a34a2643c38f07ce009cb228c858d7e20ba470c38f0d7e07a4112821f0082073a17fcd69246e0f640be8bf7247258fc1cb82ff05b6105cb1b83e911c2321c6618dab19e2239606582bd027a0ddcada48e182e605f441a8c89198a33cc0658daf079e2286173813d06ee22cc45a888b12020d0c13d95b485ff36cc1ec92392c7e3224aef8c4104560f440be8cc5106a32145fb81731b5a0bfc67982e7111622cc6d742ff87b248e4b1f8c8902fa331406588a10ea61bbc11583d1072e05cc1fb96371ada0bfc44b88b3020a05940c342ff84560f4441a88d711160bfcaa348a18dde08ac1e8883502e6228414588e111ca235c4da88b92a8e063418095349adb032c3a687531ada1e7c9d28da124ca184c7ee8fe129214e963fb882aa4cb36844c28613027e52448378fe1810a1b4c6a74d6da4ca1fdc6b68fdd0d6a3f82932c83502e641cc0c3818d026616f41b5884505ca4992839c8b3116e222c47182e5274a0a226b6cda1130a04fc839906f0d6a08041b64d69833a48da61fd1b3268130f692a87dc985b30b46b68c3f0de236aa616cc3d0dda30b261ecd691879599e0fb826c817f06fc05f4b3f87ca2cfaa08c01d002e5042578caf12cce5a3e1f283c4ad1b0e3c1b4568b822e179ab44c1c104e1255e1ba8956acff17f427c967f09ed5a1e33a87daad0b070410f553d836a54f2b41c26d0db619cc38e5681813a12fa072c01b002a0392b3fc4390a9559f61bb8346acf718dc3eb56798f2a1f5a05fc0bf04d9581eb0395d2acef1e6c2b182faaceb0bdc1b4567385ce0c2ab38c26d2a0a0882b37c2cf03c259b61fe91baa66720bc9998830a5574aac10e566b907a0be41e256698c8a192c39d56678c9a008c17d566587ae58faa41c2bd2905598e3cf8844a34b0b9c1ba91a4a8fb0f94a3e5661932e594ab2fc6d323f959760d681af043d596e31b8742acb307043ee56578fee20bab2ac38d082d50ce2ff9432aca712cc28b850aaca306fc05f8270ac9f0b6c1eb9636ac9b1c3c424564b85aa0f6cb1b40b1883a02c2b24c3eb19e558968c99624ac73180cb1c54ff8a7e53fab0ac21f2c2a0892b23c37f1a5159163fa8026ac8723f4483834304520744152564187b658fe1fc82d52c7b0e5c20b563b87b62132b1cc7150f862122013c603109e21343818715004d58de1fb95e38716105a642c2c32bc63212b1ac1e906d958ce34b8650ac63011410e562f8f8a2122b16c00901c958ae1f68d28ac531e449ff87fe91eb17fc3ed48a391ea228aaf6d5ed1911589e0f482228163018c0589364ac4b2454a4e56238da60892b0dd61b20a1588639486e70f01587e1f988fd23260d0c0c381d1018a0a92b0ec0cd2845586e1df94a2ac330dd4679561787d65272b0ac0410559584e0f0934f27be06448285611915a23e2b07c377070233bab06c35b0549582e17b96098f764a12146c28d269d581e0da830a89eb14fc27a5415862e17849254957a82a255ab02c6690fb95056a0a840cac071f2441854cd87e65332b00c6350fad4e4e0a28613068e4e4c0c551d785b2475a8d2c40d234a0c2aaffc6690fad57f61148906abd71f2432855c98852108c2c455a799e6471e6d887e71b4141860f282ae8fa33da4ae48fc683e356dcad380c2839b1a7c39d417da0c205f40e691c7034a07c49f687c72be107c69f687d10f820f849d9955715f20b5c1f0883b080246b430394052952079435d81f10552060c959880503860882af4c3c904a9471e1c891c6abcf4a0c03880650951471e0be83f9039a0f848e355c59fde3dfc0758f22ab770cb4024832aab6f004c00480c2ab2f0fe48e3558f982a4972aafd193026606226b4c6f51ad107360e6955f02fa0b5c91b558d88ca12b2ac4c237016e3d6aab5c3eb081955860618182aabf073416a817ca47348e46d955398cde1c920e6d5390b9a0e540e6553987220732a55c615019a148cae74ce9854e0aa411b919697db33a40a0813d17d913a608e8182865f22a445a431788724742179c243020507360e694ab246d073627494ab062e54e42e6817d05e655ac0be82f303665584a54412b825607341975539862e52ac0d284e905e20efc0d9953902fa0aacaaf8af92a41557e09581c3065d0c5ea5585cd02fa13a417987cb2abe13a418b83bf2956069417881b32a722be40be82ab2a42529c3678787044e022c2a2558780e60aa2274d4ab09d21732ab5c63b2abd13a62749574aac31b0c41844e982fa1f2c3de84e92abf2bd457c94a889d352ac0d2817d07be54e496a906109d107c6a9b812b03e113a657c95370f7a1f2c1ef86510d6e1e043c3872509d613a4a53818303e30494a909409055207c40125539a95624b40be5537836206bc153545f8556517c153541181c65042a82c065250553dea408d80a9b319cc38f54cf83ca) (ReplayFast.packedGroup 6 0x1f0c42553a5822a4e4e3cc82faa6bb0b9c9a9c3f327254c0e33787dca4730f8ca884e59827a587a197c169065e061a096c60107c602ec0964e5780e6476a6d6c0cb2921321e44a810491c3186c95c479587b60bfe1fb965483ab0f6ca1941b7836e55740ea425b878e0c320dbc1b7080a05f46629647036e36b4162817d198a0f1c57a8af905fe0f9c9f693b30f3e1f0c3dc825b1cae3224470947d04621c146b786510a5a1afc0f287952c9233cc20691a5123606d444d826d0442028ca6148e187ce50cc6c793b327da1e7c162817d198a0f1c57a8af9190e1ee43e1883b247223840134e5784b60f9ca198d8f27664fb43dc87c30f3e36b4162817d198a0f1c57a8af9080a58ac206891711ae23cc72c87050ca21e5467982e71cad1e5635f838f0f2939669d986e727da1f0c3cf83e70c0e2bd457c8cc518824ee405180ad030635bc08e8027061a23841738cf284b70f9ca198d8f27da1e7c6d682c502fa33141e3825b190f592472c8cf284b705f46d682c504b60b3c62093b30dce33141e38af515f24d4c1d29303190e25046b788dd296d4d4e0be8dad058a096c66283c7081a245c49c9303859e31041f394331b1e4ecc3738af515f236046438d6f0bde538212dd3ed0f3e4ecc1f38607198a0f1c2028c8905c658ac132840d0306245c08e88f3061a0b9c12d8cf2a57f01241364c13878e0f24609526585ea172291cc3fd03c20e3c47096152a4a4c0c15351c784ca0b8a72cc2e7081a396448b4c4d989a0dd462d425ba7da1ee43e183e728664ecc303883b071e0b8c130825b04ca1c140d2818307fe46b41e282f50262004401f86510d7e589a0dbc1d5036e34a28ded1bd15e141161e185e69af71fbc6bd4fe18fde15842d84fd18fde1fcc9d14e5991e6395e091830c9b5f56dc97a4d7b8fe65082579c27b068522863508d7a9073251c2cd4795881220ba2e7c04124b9170e293810689a7048c9f5422f8c6a596a0dbc17d198a0f641709637107206740db955727da4ecc33786e70e2208bc8eb837310760fe437e860717ee08b467991ad0f3e310457c8d6f079a02b43ca82e702e653dc45988b511e624e44458901061a173c2e18cc3023a048c26991c71b1e10aca0647e5916a2404661479584520f143ca957f0ca108be0be8cc5045e2fda179cd4b116508beaf68c41191235bc11582b5079a02b4ab29352836f05f44508cc507b20b84b1b8839033a0fe48eb837317ee08b40db82311ad233cc173813d2c3e23c44d98db31b62395c1e787ab0dce581a116c3f319e506de1ec82e12c6e20e40ce83f923ae0dcc5fb81732be60bcc3738cf305ce04f46208af315ee36cc6d883cd0f5636bc45988b511e6222c4548901061a0c2c117822d198600dc08f81b70fca1f8c319816f00fa21ca6d7c13d05ce05cc92481870b7a0314578964313650bce0b983732be633cc173813d188236cc6d883cd0f560bcc3688d4f010a05bc45295fd2c3d0bce1e681730f12143c6c080cd29ce22cc45b88f31116226c185824105e52286af982e1033a20e41ec963702fa57b46448cc511421b9c5fb81731b5e22cc4da8cf305ce352c62087131cad352e11583cd111522861ec82e12c6e20e40ce88a119120dccaf68d4b188205f46628bf702e636bc45988f31b6636c46798835079e1eac173888b2a7a0c2a6a5c17d19123314af6822b056a0f346a587290f021e14108850f17ee032cab288950206039c7e84d4b856a08ac5fb80cb278a36ba450c3d905c258dcaf6883902fa067420b83bb191233144508c411ad2352c3738bf71b5e22cc4da8e579b6636c46b783cf0f564ed26a5c2e107b2105c1dd9637033a20e44508c411ad205f46448cc52c1e57b4139826f014605e40da8e570da22fdc0658daf116622dc479889b19e60b9c6a58db3079e52126a5cd4b2a7e02140804e57abda1e043c4850f17ee032c6d788b71136040403d822520861a7c8ee8f9300e605847d04d698e2652ca450c17d19123314b0795ed04560ad41e68e571cb233cc173888b116636bc5fb483987b20b84b1b817d2c7e0e5c36788a10c0e4fb49d9871110721b3ca3988e491430b841cb83d9033a58dcb1f95ed02fa33146d98c8917ee33cc41a83cf019652c40b988a099870b9c1bb959495e30f3c42248e5ab3620ba46ac2e7137520e60c1882f2816566a41bc641257d075617f8cc303aa06922e4c38f294507569d993ed07ce181c41d884102fa075416d947d0e0a58dc2e4883705b619bc1fc8231235a2bc41e28795063219440c181e528e646ec15286932ce120de0be95ed19e63314b078dad19122fdc6b780cb027a36bc45b88b5113622a4a4180a3030604740b645c987ce075416d963702fa58fc1cb8dad198a32245fb88e519e507569f6879f27660f9c303817d1fc207541fc82d5082e0dcc41b8c41198a36b45fb8cf3079a0b9c09e85c91b1e048c0b696110619172657c870310760f9c8d6879f0c0e05f492181e50b9208a41e282a506324cf40c18015250517260be8cc519e60b9c5fb83f302e60f3441c8183023a0c344789193120e1724924483999e62fdc1f982c3014655c46c048378cde1c8436d823925aa0aac18c933d0306003440241d59fc235a49d986e727da1e7c67995ed02fa31046628af315ee36b46448bf72c1e0b0c1e6822b05ce05cc06594b12aca))) (q (ReplayFast.packedGroup 6 0x393a165ce4700ba48046fe41d383f2082c107930d1cc61cfc0e982cb166e391c02e8dfc966f4c840318e0885970f041de82ca83a7074c262c3c1077a07e410782cb86d2231a0e9c4c503f2082c107930d1cc609dc4c588ed0e7e01041e183bd054a074c16593211c260ce470242cb9c8637f41658e4909324972165c76901ea0dec16541d383a6314a262c3c1077a07e410783690002082c9868e630e7e20fc1e184c5054a2cdc629932105025c0c7074c53907e37f414197031ca12cde0ec8c531bfa126472480f5166d131621283c1077a07e4107836904164c3473182771312249439f883f078620f40d6970103b2264c153869d26be511432884991c8a19cc72484c51c9d5c0e34e8742ae0309e41e083bd03f2083c1b48992a61b082c9868e62adff1d3c72f869d1cd14c360fc820f130e09dc2634cad821e32b290bc83f107a06b421186790ca1131e1098ea684ef010441f85e5107a177c2ec81ad04ee109426386791142194433e869d1ce64c3490b9437902a3aba90bc62b24521da475b94371d41131e41f84c71c8639bc342931b261639e43a29440898f109441f85e5107a177c2ec81ad098e2284328867d0d3a485c7448e8d102a48a290bc65926361ac440a8ebc91a73adc98d8e86898f19cc33b84c70d0a393c729875d242d131e9868b4d1d7109de41f88d32dfe5c1426382792e065c1c722970126161a6c13b5707ae0e4cac73f5707907a018c9b288d1126225bc2c9932b0ece18ac4d4880926fa3a32b81d705265639ba263d705098e39bcb81930aae0b1a0c3428e46898f20fcb82869b098e1cf2b82d70526563a32b82c8150c565c0e3a280e8ae03391c7228e55102a5bb2b7fc83f107a06b421186790ca219f434d96ff1c86395498688151c9e18aca1a87691c915bfe74880631ce64c34b7e8eaf0ed226a2469ce911d561a0c914875126361abc32a88d3103a39ba469ce4b11a65bf675494351d393a167498e8508fa3752745c6590cae3a2ab7dd26f0a7a4bc2b7cc691259a5bde3a09460adeb092492f56f384923d8ab78c6752d955bbe1c991d6addb196423d92a8add71a1435856e9903e4a7a99ac685266958361df960c880f034420353a987c217e49d456e7827a49241bb928e8b5316a49bd526980c60a042dc9269058d5b9625c84f6adc71d044b453178fee055293bc029262d25be34892769253132401a892912dd5b860b2907eadbf45844219164adbb11f485b56db8bc2175c2c456d98c2e4e1ab6bc5f513621622b6ac5fd0b115b4e1dd8416ada33cbc4218f32ad9f0f6c42546878d0e1cd2967c5e90c164b3c9f556cd8bf6060ab65c5f523314c4ea0e871d107e4c4ab64c3db2aad5b1e34b846ca6ff1af42524f3f81a24dfa768cf3f01ee3b42ac9c2df2b2555661699558aa830e54aa054c78f9a531a29dc05d0a754ed61f293b4a8870f7ca21532380ea4c8a464c06311914eae1e693aaad8b0fcc62f56c38fee16c2b60c3bd0bcd5afe1f683eb18bd5af6b4a961f2d773c6c2428f2ca22f0cac7d983289f8b43ac7e28ffb05023f32875d0eb222e434ab5cc6cf29695ade04b83c4ad6b183c3058bf2ad6719d422956b18c1e2ca2b57c3ef291d5ab60399298aa77032ca9d4ec99e8203c407680f51d915aae20183c49d8303f407d8ec0ad531a9432856a7ad4e442aad0d5a12d475a8c76d80f71e8953b627794ec847708ec37255f3abe65a9c07e8edaad4f57cc7f756a5ad2a5a5e78d96971e595a8e07680f11d953e0637a8f80ad430ad4613569f85720afc607569d815a4daab4dc01b001a030ab4cc1ad2d3153961ef94e48253157c09456558912450aa79c2812ca91be6a7986f8ad2b5a548a4847d22bd5a660d8826ead2f11ec7905695890612248a04d058bd617a468256938bda17a456e5691a4d64c627b9cb730a4a2daa6f8c0f71ee522167488df11ba63aa44428ea6ace31aec8ee565b81f63b2ab2ac68b25f1591e3358450ac8b05043f3908eac870fdc1fc91c8ac5f3b1c77e80fb1e1d58b61fa8c5ea87f18e4a1f562b87be5534196832b035a54c2b13c60509e128760d69626939f28744e782b31395287615f82b9143904a61788128a86318d4a185627835e0872b0fd15722d2120c79156118ce2112aa76c67129d9583e458818aac0f064408d4b938cea1f525c7cb8f17252f662f685eb17b157f61ef951ba35a546c1e255f381e203d47914b9397262e7c15a8b1ea1d70a0c13f90eaa22f0a1c88b4b8fabe62e3c15c8b18abe70acc15f8b1aabdb3db412690a4910b00a407b88849ac317b42f585e91ac157ae87a8f0302ce4062a99c1ab2a65578e82e8f0302c24062aefc37d169556d67ed8f1101d63dcaa75c01329d54dae37a83d126d50a161fa817305091eee3dd95eaab63193431d87daab3317fcb17559587ea523aa61d4c3033555fe2ff924310990a168c988fd120e061c1428342aacb04fc831555d87b2578a3f2c3f30fc9551e33b87d6a52f4a5c7ed553f87160e4417d553d8ca200440e7553580ca56c40465511871e07849a79050a9ef19cc0e754e1a54a073c33984f0a9874e941e253b9a77257e2a5bc3771f4152c619b8fa49fff1d343a48ffea90b06fcacc54838c02162a9d2c35f2749255e1f58956a7af002cb1653c58016002407153b9803600540704797a3461e5c2f353b58e2e) (q (ReplayFast.packedGroup 6 0x11d472a4b379ce6173c32c802f0912498c26092db0ad2014c73988c9133220fc41d81ad0092043c09881c5037a1c9459b8e9502f2075c6f64b37907e17942ef85d9084a228475749998912196434086b1130e1cfc4b5d2e11c95232640e8e7284c339cc2dd896b04c2206c75642619ce609842dd896b00a6173c0878e4b133223244cfc6571d59232624196eb131e220c46492b100da382a4b5c5cf0b0e25aa4ccce730b76173c2f285df0bb2178c0bc949292d719e441e883b0fba205619385cf82ce387a130c6790846074c3548e73107e17942ef83bd0bb20f040d682611b96374445083691bb6205419c85df0cf206b421185d9107e1794450882f19ed098690b81d30d520894739883b12d626642e78e471d2a015413082cb28621dec2778e8f1bda122c07c881d005250ac31545cf933239cc0e986a9044a25ac90b86790856108c41f85e50bbe0ef42ec883b078206b445083691d520984165945728620b8427785cf105e18a459b899f1d5d2cde70b8de101f2512a4cfc055067226a40428b4e933339cc0e986a9044a25ac74892170bbe19e40d684230bb220fc2f288a10caa19f47578e4b102a098c970496b8e8a0b2c4b5498582ce38724b5c42b1b921d1c75447e98da22a9a029c0531ce518b6342805512d6261a0ebc0290caa2662029c1d7041a16ec62981d700a616ec4cf8b370c5a0b2c40a86810b764b8439f8987130a3832316c8150d0216ec3a28dfd0c561ab42458489090618b432a8e1706724b84467894d0fd1385e7248e451c8e515c7274dfd930e1cfc9708b36933f014c0eb85bb166e267c6fe80551352122c0b28e390eea38c24cfcdfd0596267c32a8e0d82ca38da4cfc8150d021ab44c3873f133e4b8470b8e50933f2cdc02a899e9bfb20543408745059638347278e251ca2195470b86b1130e49843468dfc9c2f120c6fecdfd1c8d38363a282cb102a1a0402a927f0e7e261c0b28e391c6e4b0c2418dfd1c5d0b2e41f883b059537f641f94409b933a447418eab0d3a485a2ddc1d31ba50b2e13094d880a7075c10683c1077a0d9c0e980531ba62cdc16586a10b750b2e02a8425107e20f40d692170ca2194c33b82cb18a637f46e488069bfb38f475f881b28cd372602a883d0bbe178c2da87ff1012519c7194c5382ca38d2165cea709123a0a029c1d7041a0f041de836703a60b2c90b827700a5077624184891cfd014e029883d18a637246ea8dcb1bb6373c19b87ff0cb220240ee4dc982ca314e41e8e351c7a38bc7169705100e1ffc2c9880908c24aecb7642cb83a60b2c6e58b3782ca3892165c1d305961a6c6ed85bb82ca38f2165c1d300a6075c10683c1077a0d9c35382cb066e38ca165c5df0bc616cc16585ba930b19543a386ac8b77074c71781651ba10b2e40088090cfa4c9439f8987041a074c59b89850e8a0b2c0e9862b0b752cde4048dc91c6a38e42419224930b26140b28dd8930b33d43a685bb82ca3752165cea70906374a0ebc3c1077a0d9c0e983c30bbe178c0d682250cda075c16586930d2e0a9c2dd89851cfa39547368e3d1d7a0cdc6294985877a0f041b38985166e0f0c1de82a71cbe391c74b8cad8672314e1408c5e966f0f0c1de82a718a6389419d8b3698a70ce46298e3918be0a047144c5386722cde2cb8cec930b0f0c1de82a707820d9c72d8e431c5639c473c83410b2e2612263c339102633da165c1ad03a60894336883f107a19441e083bd06ce39cc7258e33066e29da13bcdd31d2211f474141d7907e20f42ef8695100e507c32841d383f2082c10781d308ee131c0eb827726de0f041de8367107a177c2f197050b660b2c400880710121a6c7398e9108fe392c7318eab2dfa2cdc3a8865504c52cde03189691c5216e471c44c59012427213bc4c703a6083c10581f904ee5c1416584c51d2126161408c588b9f20744088e7c898b11fc7258e631ce63abcb7e8063102a49fc32a875d04c50b2e748847b1d0509de0e9806b08ee41320ecc83f2e05075e0e984770b9d074e10981d303b2075c74941d983a6084c986873f041e39dc0fc8e4d041639940ec8e3524c2018c348936525a225bc2dc92cd04f20ccc4c2859325823aca0ebc1d304264c3439f820f1cee07e4726820b1cca076471a883d04ee383413f805b259a075c93f867d0666314c75a4277842607e4105820f03a63994986873f1cee39340ec8e3508ea13120ecc83f00be428419b85b90cfa075ca2c8eb283a74c3439f820f041620fc73181d305961a14719805f21421f7c0ed85b91cf239f413c946283a707e4105820f1cc609dc4c4892503a619f434281d92e09074e105930d1cc61cfc41e81d305964c840ed932504f20ccc4c28b370d42314e2d78806966f498439f85b9264a0ccc0ed82792642179441e85df0bb2178c59b88070d36264c9054b378b2611844c98e08930b0ccc1078985132638124c2d30d0e7e49fc4c98e12859707e472541d983f21094020883f107a17642f181ad242e19447228677038a394c5b18cad1c2d074e0fc820b261a398c39f883d03a60b2c35085af100e0ccc725932103b209e44c28e0a85970b2c0318e90859707e410781d30002082c7318277131224941e183bd05960a9c34d92171c8a516c34d92171c8a391c02e8dfd00ce20fc41e81ad03224a0c071873b1bc2007ca5484c90ce6) (ReplayFast.packedGroup 6 0x551c73188091d3a37242459228821b485c33c8423035a267c086415f82be09ee73186851d061224985931b11921d147558e9128e23aa20ecc83d10760c8433b87dd0ad23a0c0bac65909124b6a0afc50f107a20ec0ba865502be0c84aa38e6310121d9c3158477111a3aa20bac685107a20ec0ba83212a8e1314731417584f605d40ec84911cbd09eea2b8e9083b305d423b849111923a520bac67907860edc2ec85e324de25ec2c682730b390436086848b0d5e1da4b7f410d907e17942ef85d91cc23a3c75188a10d3a3a94750880d0ea21ab2015c0550596014c104802b0912120c086415f8caa195c75c8ea328ae3a62086ce630b723722015c2cb00a6082441e883b1cc600ac19095471012024c08689a0812700bc0af402b80aa014c10482cb0056398c2dc93210d0a4c94199931904f20c7c08680931d7638440ec8e99132618b471d410d80aa014c10482cb0056398c4c7888324ee261c2dc9321263209e47448e071bd6025408687df1c5a01b40ec89111cfd0436744883f28c63a32049c05500a60824165802b1cc60c7c4c7888324ee2624492898d1d164c6413d93210d0a4c941f881a906e620cc20d802f28b64b6c5b1856b289e05d415c82b501262604175878b0f461e9c08684b710da04dc44384fa821b1b641e983ae8127014c10482cb0056398c18f898f110600bca2780fd1312249402a8e8b25b615ac2b68b6328b6106c40b927713464c6413d85b926421a1499281a906e618c425a86b10db21ba448287b505ce14243ef816d114a024c086886c8a130b2c98c80530412398c13d83730d0a015499283f1131e220c017944f05ce0ae407e841b24ee26242dc9321035220ec1a381370c5a21b444489450a121fa41cb8d128fd320ec6c346d9915a21a40b6813710d91ac625a89130db10c7e74580550b721a149928333263209e435786b10e8a20243f4946f10fe00bc98c82bd0576513c4408925063e4b6a43fc83d1d1a46c474447e981d23aea18fc83b0f5a1ea469a83911995057e32c883d10760c8433b87dd2a8e15a44048435231e5baa015c0530412398c02a82cb0d0a014c10885b90fd2057c750876901fa21fc190831f1d76388432b802b0d5e4c3ca27487f80aa16e49908e0f0cf2108c3429325066620fc2f285df0bb206b44b58ebd11423a5c43f92771bea51cc75b944d130e49844b781411c7201b4442487f90fe220c930898f12de18ac2c98809100125ae02a85b92642383c90b883d10761f843ef86a71c7201c44428df524ee220c4c7946f0c563aec4049546910b0154a3980951d6e4844a26810f131e3884441802b010d057e3f482cb2642485c98c82790d0a01549928053107a20ec34d888512d649dc0af8999119251bc4d48b2128e637bc53c8df6964320f441d8e9f1d7229e63b493612a8d26a633c883f10760c840de8eb91bee13bc39249998596014c3428055264a4c843f492170d36221498c827912d6057c3ef92770666261c930896f0b261f9c0748999072a06f41c88c49056634ca4ccc053042208244d491ed133237724d4cddf133351cc3c4415f80aa49dc1998e131d4a37e43b480fd010e00ac711831f28e64614a26898724c225bc2c9814102be38f24b5c685107a20ec43f888324c2263c4b780e90e8a18ac35788090fce195c4b58ebe910b485c34d869d264220f441d8e091d363a3c3ef876901fa38bc4428883131e51bc3158e99101225ae1909546910b01b402a9277010e37b4015809526ce38723f4c0550b720b2c9909217263209e43f4898f110649dc755869d0d3622147048e9b1bda1f7c04a90bf1c5d221690b82cb00aa16e43f489871d561a6c34e931904f2014c10881d301d21dbc9908eaf110a382c3ef8095218238ca3f4c0550b72485c165805304221fa434d8eaa8fd3232402a85b9242e19e441f883b12d61a743f491850ede51924b5d2170d4e515c75b48c98eba51323f4d217263209e435380e90e8a2044315459d863e4a92263c83f07860ef434e935f054a1d0a165c05304223a9a0afc06d021e057a0edc83d0ffa1ffc2c983330595014e02981db1d4d0986910930683b739cc0ed86bf0d2a0f041de83691d5e131c72541db835a19b40bb820d04c239cc0e9883f107a485c3288e9103b611f42ce87e910762c1c5888853162d16763698aa685974bbc4b741db907a391434881db1d1a0b2c3fe87ff0b260ccc13b92d1259250ea165ce5d076e0ef4369841704ee29e20edc1db1c8909860298e7303a606b46ea820d0cda0b2c90b82608597372c6e683c3077a0f0434a869306d2376c1538cad1bb109860bb8dd11b9620fc41e865104c2376c13b869100c620f416587fd16421ffa165cdcd076e0ef4369841714f109866e581db877a0f043f0833906d229da0bbc83f107a1094b1940538b7609840e986a9044a39cc0298133106623244cc841d0d06015c24181db005e1964b768f5f1312261c4c789250e7e498496d926308c217bc2a884b30c2205d4486887712d616720bac17502ee37040d4887083b7120c02b86831c8a26a474681db059618aa0edc48300ae1a0c4c3873f24c2076c992846104f20ccc2c992c11d1226748f68e0693534b8493589a8933309844cc8e8293531a144d482cba5861d141658e869333232473980530cb212244cc8b37124a262435896eb2e0a))))) (q (q (q (ReplayFast.packedGroup 6 0x92437c96f4869f15ac2b68477069e1512318cb110833215458b434f8b761d1431d84250c9a108c21486311e4218b43bb87731e5e3cc434486d70d1a0d3c3ea812f23a10d3e2118f1b1e5e19742608419069e5b447998b0b13862b7437b87a113291a3631d864d0fae0d3cb688f3316162b743d68a5c8c6316ec367862d884a108cb4b45fd95f2173e5838859162d16ee2b684770a9615aa2cec4eb04ca030a2b6c423084a09dc2b584fb884e10a427d456b884a108c2b58f1b1e4211e4791456b884a108c2b58481090e45022b5c4250846450c23e91568a130b84b1e44fb8c4e131e31285e6898b1d048d744b789123c7a25ac019002202321e9c3d52ddd0ebe21284230a861b44252434f8bfa57221a4c60d15a10c8649e84ca863f18ec32687d7084a44948b296df10322c2a165c53f29e909ee01e950883d744642cb905c83bb0d3c1a441db8db61b7c15541d98c6a18fc39041d78cb61aba0e9c04312fd07362c5938f0b19071e32f96f4838717e4b1d415f892a3eba028d1df00a1043634f874281631b34a7a40939a861cbc6a8408783ba374423d8dce80a706a40584051907e1a7426387750e7500ae015805108ee477c0ec405180a600ac0fb81fb0b7607ac0868e711d26073402886730cee071c0e28e951d320c7c0eb862b131224940ba8b630ad24a4470e4051859607ac01581fb00a60434749865903ea397c0fb8e710b7600bc0af81d303b609ec0e18321075e3a5c98d8989131e2494441945b010e0594260804f00a238bc04992eb1c110ebe41f883d24e2397c73883b7077a105c20589d286433a5441f85e5107a17646f684f91252092c2648e97144a49c213dc1d303b604340298e9503d600ac0fd8e930cb207d472f883f107a06b40e7953d008a1a7c6f689291d2d076e01581f500a604340fb8e710b760f0c1db827b04e5074e01581fb00a6043474981f71ce216ec0f5802f03ea074c41f883b03b62624492817528b605942b484c102ce38bc3928e1d296a06fc94841db839a076c029810d1d1e00ac0fa8e5f03f63a4c0fb8e7103d620ec315931b063e3a5c0de876f237d0736029810d005607d472f81fb1d2620fc3a28751039a3a5a18fc83d1076202440d95471d310b2e08680530b7600ac0fa8e5f01ee37b40fb8e7104f705e44c2410d835a00ac08681c5038e19dc33986a503d6057c2dd81f703ea07ec2ec85e30596399472d8e6b1cce0c7c13d81d6863f20fc3a287470e7639a2165c1ad005604340e281c70cee19cc35281eb02be16ec0fb883f063e0ebc1658320875f00ac0fd81f70b7606b4086867702be071c0e2831f18a639da190ce731c1a075c0b28e3a83af206c3158989124a2d8c0eb81651c2a05e46ef431f8bb2178c13dc58904f50b2e3a2875d0ea21cec75b427b9ce64a442e741eb9d06057e029802b035a057a0edc02b03f6074c0ec86a5242e143c3528077265107660298e9082bf19e4748810d907e20f421296a881270f0c1de88050555014e0e98dd300a600ac0fd8ea680a700ac0fa883f107a1a0c2418053084619e490b92710d46024c0869437107e20ec961862b0e8a057c0ec92291d42519475b41d9907e20ec73394651cc1057e3b4874f1cd10436049802b00a6485c35181eb03d2120c341898724c250ec2c9810d02b6043c2e7410d9c661a347574093805607dc739405389061a0c02b802b03ee07d4029810d1cb639bc73d8093038606f4995802f1312263c492888328b6021c26080f701e237a44028e04821b014c7418ead102a024e33b883d1076551c3ee88090ad25bb48c7817480a7120c3418057005607dc0fa80531cde2d344c392612876117c2c98e6f107e059c0b28e1b1c5a25e4039810f2532056c983961303d2381c3a185031d11014e01581f70126120c341805703ea07ec017817528b62d8c2b59315130e263c93088832876117c0438d3b00a6043472d8e1901ee05e46f4410d805607dc0fa81fb1cc6059407b810d1b7e05e46de410d896618442f7879f1066243443b93312341014e241868300ae498422f84b3287618442c985ef0cae10744198053021a206c0b28dc5121a21dc73191a10f1603dc07884b3121223bc49b8971128a134431196530dce1d7439486d710d62bec5748a9d0a861e0a086c8331b8639f4a46868d115e05b2029c83d00a5024e32b84830d0620f4491892524c22624a1d946f25522d342c98e7d1012014e35187fc8057392c2dd82cb00a600ac465892502be0764165802b0e7e261c086848300a608240af809311922344441805524ee1a1441f883b1d161abc3a281db28de37dc13d8eb883b70b2c015873f130e043424186850d5e1d14954880900aa014c104815f0126269c46488d1110649dc498896f0b26076c18f88010d360e1c46994731be90c7e41f883b230a37e413dc26929b1076e41f873b03b63af2049c4831cba024c18f415f85960434241802b0e7e261c029820902be09ec18fd3151cd509ee0298209059600ac46888830e7e261c086848302be24c44b7859300aa49dc46485e50bbe17642f1827b063e3aa4a399492863f202490b84550596014c1088387037a26a44008657101a1a9c8559185287a3a9213dc2cb133e4aa20afc83d10760c84aa38e6310122682086c02b0e7e261c165868500a6082441e883b02be09ec215810d0642) (ReplayFast.packedGroup 6 0xe44a9f83c504522c1c00c802302aa182442f8a2f142629c452d89f3027a0b0c0b983f324920b9c1e68e2713750bce18f8af90cfe0bcc583835d0e7a217c523473d803e1924a3e823d07ce20ec31d80230022193439e435d8cfe51f4179801f0c9208f41f3883b0c76008c008864d06ba1cf6abb81cf05f60f141cb841111910d7618f867f28fa2be4583835d10be28ba1aec31f15f2067458388d3063e2be458382b7080e22b2179c019003e0c7c9d98af90cfe0674070864928fa08f437386d70c0e0f9c41d8023002258dc1fb838b05620f1417282ef05e60754098818301460d7450789ef148a28ac52c8ad902e60fd4065822b079a048c6fd935686bb0c7c9d98af90cfe06741f3963707160fdc41d86070dae51f417980110046007c324823d078a0bbc0ea8131030613ac1588a4d06ba27344e4840713c10d7632186490e7a006400f80e1252a2b42179c01f0c9208f41e282ef05ca0ac4199860900320044179835d00f602340ff84771186244403d86090a6a217c5238a13120b0fd46d648c38032007c0708425141e27bc5228a5915fe0fd4065838129223efc7eb852124f50d76008863b003e192411e83c505de073c00c80e10c12088c1ae88c3120a283c4f78a2b14b22bfc0b983f5019608ac1e68381031a380c839491190be27ca482c85f145e284c2038ac885e70bcc461ca4710be2912179c0110c76073c00c801f01c218244618a0f13de28ac52c8aff02e60fd40658381031a380c17948c38032007c07088c311a7217c50948c38c8618ec36a84770982108c456872f01a2101c9508fbb236e3f9a456c85f159119fe18f93b327da181c1f3883b0c9218ec011864d0e420b6c33f818304be09a445688c305fe0bec1e2840f1193006432191dd00224aaca7848c3884610a42c595b0915b4ecc1f38607030609a43ea840f26211f56aa584168cff0c7c9d986490c761c8416d83e7084a108c0bc87d5115a152433f84a4915f0af488c48ad884a108c2a484a68fab0c7c9d986490c761c8416d8019003e067407080110a9a023401689d7147a2a6c15e8f40863f0b849f693b30e220f9c30387d50306502c0ce96c90c860c7c8eb841707ee22b436894f0915b1b5c3048af9005a275c5118a95140a3bb451e431fa7da4ecc38883e70c0e1f540c1819d2d921b5c41d840f2c6e18ec0168323023a182432484250846007c18c83c5047a22b436884a509564b7c18f8203055122b65338a532dce2812451c70f276522869d5891691130f94388884a910b0f949c14883a03a406c27f8f928adb180c2b64881ad5e04fc947487f86fe5272435c22b10d30344a8c4833827a52da40dc515275920662ff88158e224f42406c8a306111fa630a81730aa2534cb5747dfa3ba08923eac011003e5b24ab380c28f6b108c21494828f4f0f9c0c147a3870a2f323c1c7e720e91d063018da88e6b0b9c1bc87e726a51be62cb908c8db317fc2c546d79076181c8d1468d85de0e141fb83668d0f1b343c4462d872a54a227dc0c503110ebe37483af09f515b6213842327c513ee316856d107613ea316c02d084a108c31684a7154d18b64fc856d0bf2109c0d184291076179c03d8b0715a2148c316467f8436084cb69826c8c5b186430486d88b770b448e2456d805a2a9c2b68b170da61a322b6c423084a1ba425286d70a7a00b432486430c76004400f84fb10760edc1e1802b0e761c742b6826f018618b42dd8b168c5b00ac71f8eb11d6e37cc33f8e668adb108c21286e90956085437486d70c9218ec2118425094a14f427d883b0e3a00ac1e183b7078219347548b170b7609d40bc856d06521f7441886870c591bde30b85b08dd300b455346d9952227e450d82c52a0d1b5e21284230a861292346c68716211a2e3ee88308d13286c0658a4c8d0f214c583462d95fe1bb455b45bb8b762ad437a8a2a8b771bb43778a2483d707ac88345b98c2e16ca2c2c3f924cd15b6211842901b115ae2fc834f8c2e18a218fc019003e4b9a166c5971ea909de3a09252805b00b423b84b480af091c7c3402d884610941a796950ad609dc3218019084e193421485bb0e8a1ddc3be87730d9e1b6401686e9042207ec346840b059a11f402b90dd2296453434882810b721b5c97c88cd01ee03c44cd8f791fc61a1c8a881810ffa4a0c30d85e6859b1d1421290e122c2458c02a82810d1616e436b88cd13361cd2016c56b084610941a796950b761df436c86cf0ee61ddc3a2856d005a18b4102868d0816161437b847d0cca45848b181bb04921b5c460868911da2104166831f0c6205f237bc423084a0d3cb4a862d040a1a342c2856b0b761df436c840b005a1ddc3a2914b0cbe09240dd88c111da0214166462d869e00b42b58423084a5a542dd877d0db21dcc3bb86f708fa015c86e914b0c5a453237bc42508464504870916122c6015412496f70b71161617e856b084610941a796950b761df436c86cf0ee61ddc3a2837308160c14181858508fa0c7c8b0916310821b5c34445858c761934211914f2052452c3ed85850fae09249e8895b07ca2882374c34f084a108cb6e90bc8db30d3c212842321fe11f488346b1805a46bc3318305118626943da46af960e2194548468d869e1094211912508fa447a316c65f049251442dc434f869e16ec2b5862d0eee4eca344c65d0076)) (q (ReplayFast.packedGroup 6 0x54ea133d3eb04ce523a54ec0851dcd2a6e947818a952b54d47d34a91885a40a253cc3e11099254e79f9246867704fcaea426792a622d212ec25d04ce0f1219bc33b066e435a19cd0650672413a4a5c1b713d114de23f853712964c9a4e4c63f07120bbc3208635139129de1f28b3f276a256c38286508f6b1a6c4ad86db0f6929c611891bb076209ba533c07108dd298636d869d0ca1297692a85810fb9296e366882694b31b3c3c34a53887a02f42794a4d8c1a2f9a523c0cd0966145ca3a4a458c2e4cb251ec60f2c1e188a51bc04729da114c33a8850945f1b7404c84be800b0014b154a2b800a5532512c0052a35288e00295fc94430014abf4a1b800a54c23ddc0050f75051e0028146942700146bd4a0f800a3f42013c005004d281600294ba8dd7001437549f9800a54824f9c005202527be002952493c30014ac149dd800a525a4ebc0052941274e0029438939b00149d149c9800a53124e1c005295126ee00294ac8813001420449a9800a503a4d1c00528312606002940492f300148c64929800a5082456c0052805200e00291d48fbf001494047d7800a49c23eac00524851ed600292348ca300143284025800a009238fc3d50fa91ba68f9863f097d14062808ffb09fe458a280c4fd0a023faa36bc06b2691195e340865725591abe021844c8d1320fc41d86670e3919fe046803f0305193603592f48c930a1c02d93348c87352c48b463b80560f0c1db826d25da2652318cd7f19061cbc6d145fd812631b22e7c6950ff9137e07683ae896f18d43fe44298ab61622213c1830b161634023867509be113a212c00504e609bc04a91ee88470efc1da8328875f091c979435da9da5a1c4284349801a200a058cd0b10c635ca002c3af15f200144d184b701621aba179c6e7059702b42f594de81630f9caab89a8803f1b9c9d940198fee2602002c3af15f20b2c00285cf033a02c400c801f01c61354179401187ee0042197c38524350c7e1fc82d123750b2e00282df07ae02c4321863b0032193416582ff063e47741cb86cf2c7a5504ac9822507d20fec4fc807b10621f743da811d14361a2453b8a61027a0ddc197431facca0012165c3af15f218c41d7831e805b0b84b1b4023a7f6188a008c385218500160028607075e0c7c1ae83d90596192431d80230022256c9f6872109d6060c09882f30646565a002c35d07b20b2c287802d075e2be4321802300320044b4985fd084a001430288ad0a7e27e4304808d154e0214311897711360d2427587770ef6060c17f81312dde0e4c3ef43498162109c21184f90146041c158954e800b17f421283af15f202c4324863b0e4a27e40ce867f0d9a0d2400284288cff0b2c1d7854486bb19241ae863b0cfe1c941d78af90596152431882cb075e02c42a286cd138519fe1ae82cb075e0c7c2a44429957a286c51b8eed14990d7633f81d508520d7233fc4290c02192431d842708461c7c27c81790f6910a61658019002214fc04683af063e180431d864d084610a42c4858b281619fc09787d68cff0b841cb93ae86bb1b5c1ed802d075e2be417982d506b910961d7863115f10b2e37482cb075e2be421296c90c6202c436682e10f0d109616584270846589c324863b0e3e109421382cb0846589c324863b0e3e0ebc17982d5084e0b2c21196270c9218ec38f802d115a0f641d78af906ba0bca212c3db075e25e21aed63706b90b2e3748423084a129433f82cb0846109425386490c761c8423b8011003e086406180b10846450c8b5910b22da3dfc32e892885970b8436882ca8cff0ebc33f8af8859702c43c3402d907617f40168aa7016226ec41d86490c760b2c39289c385c21e024ddc83b075e2be437489bb0d9a18c24ddc83b0bfb0ebc2fe499587862652058c0b1075e2be24d4c0230022007c1f386072aee559ca1981312ac126869f683e72aee15b630387c5096b04c40c14419a9de5aba058d5c101622af425a89f90a5615b43b8876d1352101430f84250046006421189a1063e0f640ce841916220bfc53b8155027a41ec83b908108f6129455349a9957a27e42958011003e268c5488711146e030c15f80ad1ed515b62b695c1016212d455e89f90a56187c008801f063e2c5c4d482df146e030c0568f809353187c18f84192bc22c423d1c3d50f452686548819d143512d6ae0876f096a15b69d989a2896f2a444318b10896b19243218743096a57043b793d10bfe0f6cb6791d7072e0e44ad844b58c8619243a18419134e2c42058d5c10c92190c05887730a7e1dbc3ba87432766268c20c8b110c7600441cb963f07ae0f5425a81cf044d02c6ae0856d08322c444d086cf01622a9c25a84b6816310640588b10934f0f64b1f49a581960ad47cf49a3962e217454849a193f21484568499f8c1a188a4cdc71d2ba526663078622932b00ac1374087810e3a124c9c02b07860edc168826e931f0334b29498d913a06322c2c2d10b0926160b3900893030e3c9ef473d87aa1cf24bcd63f05e512de2128423096e3c9423d84831e3112de2128423227e12dc8ac496f8c4624f44bb496b91865aba4a2c939280d24c61f2895a92271ca428549118da20232469c0cf2ca5232609196e6918722c431148ad8c0a468a39ec393082d19fe33f8aad0a42277233fc52b0a2627821aec19d07f2008c32682d5082e) (q (ReplayFast.packedGroup 6 0x74467888307ce181c0c180c32aae06dc4e5c8651605233e24d84a3072a09d40bd8179119e15b444148cf8936128c1ca827527da220e57a878d90ba2c4a251c49b0946233c3c6888306462c344e5885727da28c24e5c9cb06e604744e79617123222a450b813d02d9273e50083ef293a24548c98dbc9397067c586886302f9220e5868883119e0f843c6800f003a181c0c180c307c22184aab8b0291072c4c24d837309461e344e58a2d14de585c48a919310ba2bac0cf88829397215c3c649c5938a2c244308b00938b215c42d8afc934b129c10d84a4929b0f7cb6648cf8946126c19c839891072844a408ac68947128c3c6c3391519128e24d838709461e34431819f15e91fb6290899e8f1b1e3451c89ce8f1b0dcc3c68d7b02ba1fb41f7840d122a464ca73885715951fb66bd885714291e361b98017003a0fa41a8835307fa28cca4e80e1122a245c8c9878d1faa285c0658a488f1b0ff41f4878d13fa539c51f478d802e00741fe80e107d20ccc0d78a5f142e05ccb5780cb134a37fc7de813b1a961a3c992878d119e25343f644a389360dcc19c8a2d094628441f7949d122a28441f7919329ce2b1a251c3ff033e35ec6298aea89370ce454689cb11062874b2e8339035e27ec1bd8383153e1b4424d84a313e22bf44e28a4f143e28a48684a4fa20a28a62918ac6943f49ec4ffc523221527ee50e965d0672003c00b808d0da2271487a49cb943a003c00b93088f4f181c3d349c5938a28a44e582c113d927164e88a830586287a327ca51149e0dfc531456d801e00842b6433993aa27fc4e28a7b07f20fdc1fd8645002e008432787ff146629244fd8155035e0e4419bca7d066e0ce482b433786820cdc8664a7da1f60cdc83249ff94f60fdc53949fb856a27d24e2ca7b07f62a641fc89fd13f629f44ff83f70042005c0aa8a9d056a271254ec3fb07ee28041bb81af081e4334322965d20ae43e41a090fb103e4b5a54cca7b07f228cc1fb8a7307f6005c0108155027a26965248017003a03844d289f494fb2a4c5898a7d14f60fe41fb83e9106a2a640b98a5f146629cc52483cf04560b9c44588b3154e27d254cca7b07f6285a53eca7d04ea2bd2549c79f27d929f653e8a7b161a1e7c1d8884d0bfe297c3d68ade94fb2c4c58687ab14bd29ee0d18a7d14f62a465488af494f729ec41d8b12952321545864a7d872e29ec1db841694f70f648d64a698e360f94b4c4a6587f60f6c8d64a43872e554a4f1c9e3162528ee38e969894530afc1628a2894730ff4a084a0b93da032c5214275834609d24eac397110706bc0078017035a4aacb2e45c98a8653ea13ac19f13aa2b7c2e48617243e220c5468a390c52156c30b864b0c8a18f40d781b1002e06b400e8a0b1476162c0bc817b01c647cc23b853d09321c7425f82750bce0ef4b3482af139e0b8c6e68de31c0239048578e689477191400b854323e528e630b801700424e1c98b8a449417191400b920893bf0c5c0bc924a8b93297c54689f5033e220c58989df06fe0f3c50b8ae32d5e464c42d8915081a527415882b90b91277e1f78a168b930f3c010801702ae19140d8864f0366285c5718a3314922c0ca4783e30d9e17246b488b32d32201c55c89b50dce209c2f9966293ab275400780210ad204c431e864f11061f740cf8a5f13be2a243d9903894071b4c41649df9626285c1bf87b313be408a4f1c85b1605277e00b8021071e0554539813d201d27560918a5e927717d431448f191e224ec8168487204924ee23e8481204d23c67718ee108f23b92441cd7b07d24fcc9d993ed07ce297c2fc800f002e0084098819f0346060c05194ed1b8a278c4418a0313a22a0c09188f1057a28e41fe815514c604f45289005104a1d9c80548f193a2028cab88a7a9107285c05186e70f3e17e441d8017003a23c4314861701c62b3400b8645239a0dfc091879f07d2003c441882529d2023450596bd28fa275454c8b2f2ae123c61bf8123078e028c37383e90c960074287862509d612fc2f3854f127623c412d89df15662aa4162957091e323c44799193122e539c20682c51589277e2f783e907560b9c4ec8a69158a0ff416295fb147d27660b986151b5924ee0b989d913be17bc259861509a2242c49d83ab26e5282e091800f002e023450589d915222752505c37f02460f1c1f48a0b081a0b1454e8a9894170dfc09183e9122e246447988a904b60b9c5648a6515322a4c1fe82c52bf628ea4f1ca0b13c629f456a82c52ae22afa6e2c00f003a4e44aab80c29b8714f43144dc1ac4a539a6dfcfb7217936f6a738a689b5b12cc4854a5186ee0dec5284d7b90760f9c8d64d3b8c8a06bc32787fd06d9344e30786151b0132b61d8836698a7314c5448855150d314e42e886316112f36173967c96cb14549c24b638d2e4c72297c5310a5e14645ba4b4d83c2486a59bcf411d923b0476c80f71e852c865908eef20d6059c8034b2196423b940b2901c9643058c0b08f0e962f0aac4e982a4962305f45b24b0b8ca2298434984a4960f0aaca9b89f895ff1fdca884afb8e3652ca57cc8350be223ba574c6110a3a115c2864adda9ce1484ab64ad98966145c44d893d10f20404266850700f610aca294ad18bde542a564c08502e12af69fd8104956f158c0a485b4956b04fc82e4aadab56003492e4aa78c1e) (ReplayFast.packedGroup 6 0x3345d34a6f82f24afc09845cd8b9a29bc541c85d10c636ea537c5cd14de34d253bc979033522ae455810694c3539409782ef07be0e1c9f38329005629b404b8a61028e04a2537c8551a652986177838727ce079c0124a4984620ecc17a826f14be01140124a3b89ae4a8c90c4a2185a6200caa74a1f85ba06f4acd4a1d87ae142250dc41f084223ba50bc703035d284e366853f095d283e259818d116622dc49c889b10f21334080847d0a0d28161bb837b194d28062fc885093f30b3c82849f589ca58424f8c3cb106a0fbc1bd8a1d137927be056822b056a55144f149ed856a08aca9694bf13c527a65888cae8f6f353c42c8d54860f0c1c3db81ba93c319bc36e81ae800b001455149dd800a2a7a4ebc005153127560028a6e93a3001453049cd800a2c2a3dac0050f6927260028a76938b00144e44425800a10920bbc00502ed1e5e00287969387001451049bb800a286a3ddc0050f75051e00281469353001450949a3800a283a013c005004d26060028a048dd700143754979800a27e24b6c00513c124a600289dc875300141d448cf800a275a456c0051399200e00289c28fab00144dd4409800a1022328c0051351192e00289a28c7b00144c04411800a25e21b0c00512510ce600288ac84eb001440141b3800a25b20d8c0050fa906be0028650804b0014012405f80be4b4a070c3611099008625989ee802f4fcc098400f8bf618a2002c9ed000a003c01089d5002d008619c800f800a233c007802101c2068c20841ad8c2e4732007c1a3035a09d400741ad835a001446781af2a8206c41c8800e836306c400288cf235205e450f41ad800a233c0d680050c9618f41f180c1147506b600288cf036206b48d481b289373ec48db8fc8882310444e84339800a233c19c8a9116250ce6002802101c227a424d89f0836709d40d941ad800a06c40d692fd06711e363bc93b289470f843ed40b3812202ca00ec617293d001600282d713da128c16a8005800a0b6c00e89ed094506ce4e28a831512214c543401d85ba001200bc78d15e900164f689f5000a068c17081b716262164581400593da2c4c17189ed0f1a003c0028af4801f28045464005949206bc0d686cf04ea0e541118a8d04ea003c00b81b3035a00741f6819f142e17ec1ef800517ea0234194879f15be150c08e85f10c52099c30b8ae295670b9c44549ed804227d2208c9ed004210423c6c78d15192aa60e095d2954718044019198953f0f6c0134a9d8f0e1b6c3c44a9981be0374012814724c929fe36782d714fb0894020821e84b309640614a7b85ea4f4a539c58723c929be2ff87c52b321c2437e884d104e0ecc35b92850ca129ae365960294d317cc25985d094cb026426d9232922703144894a5f85a630a252bc3e71095295633486671091294e006800902b5290680f81611e2128ce1fe83bf05ee2c5a506c3c7141928161c48a0484bb00ac12e4a318c0a294a4e7c3f3139d193624c864c880f0ee4b0642b7856e101a1a7c5f5069d28be30d8ab6945b0f5cae1432f87ee0cba214c5f5085128a633496e8913b0eec44e44e189c228ba4cac3b71329289e38394d6866b0fc419a4a1d87e2545a4eec83b2ac50ea6a5789dc87370e6c1d44a0d87d646920f8d4eb03e128161fe8a0492af0f1c4ab4a0b86fa4dd24f7c6112a85278e1e894da93c30e244f049cb87ee55724a5c3f3198522761e189ee9067157c2c547b1846235a2321c2b50f4903861f280e08adb20ecb4744a393c62a32059c0330166497a208c86510c227a451889f0867b0dd4173825a81c31c44b4c402190760cf41f291ad067a0f9425181ad0c8628a4207841107f20fdcae38a2d14d203840db87b1014605e450f889d00420af43d28a168043008400b815519ea28342b6883314ad22761fc8a488c9f1484aed4643867a128cab3864e867b003c00e833d1af6190c061817f0946555c327c64f036d190e208833881c3005c00e819701c10cf619e84a30c86228c4a546438c860cf4451864e8c8728b42088d7a8adb282c506449b90be2c0a19ec83b09360cf41ed841123590cf619e84a303490cf619e849b0c9606bc0d68d7b07ce1e9c1ff864304464fb4191856d0731193e4e58a8c8c8751549d9433d8936128c0d7807b042a2ae4327817d144e29540568d7b07d2104453f81a506fe0ffc0c984011ea23d946f38de5293a29ac520833d0c85193e158852b113a041c44d891b0946181c6bd83e9082206941ff8a33151a527450e8da90c9d22760568a328c8b183c77644a38bf228c41f3889d27223714aab818327da4ecc52f84a31ec21de43bd8645042a18a400b8617256a34ea322c645002e18a4257861708e65af45514a5f87ce2274aab9391033e371452f8d7b0042005c0aa8405080629cc50b8a33157204f415f80ad05ae3d3a44ec89d14bd298e191839894bf068c5464a518bf218a2527c56726d92276518889c947f0ff41b84a398ede1dec1544a31a75209d2516c1b1035a0f6c1368338945320ec532489d9606218458647b18a5614d455947a5954e032c44e46338f621e943194a1f836606b41ee8328943b0e0c1bd8a6e942b4f3c3144a11870e2d32500cb1310ae2c324fec60f249127ee159840c939f0514aeb48cf893627d2441c6032c990a0e143828321a1126e19c8a8d0936128c1ca8275001e)))) (q (q (ReplayFast.packedGroup 6 0xb7cb1b4a3787ae28da581d53b24923162580c22b056a095257ec5430d0d2bee15a822b13c5170e04285c295f30214af74af7952e068c6904af5819603346394af39dd60402577c71301824e7a570c4a50d4253a256dc0cb0206225444b919312724ddca9d4ad78872284a54bca971b4113d638980c109e91ec616987b0952f369c54b8ab085e30fc45e641c985a608c41f18401295e483c0e4880305562c1c092919d05e2178cb034ad5818255ca569c0a329c92b3e107867a958f22b4ae94ac38a4214ac6ab4a97833a2a5a560caa51b4d0fee1fd8a1c95770b7c39e4a97952e0692558c85d1a412a5e6d08a971557369c42c8da2952f2a5c5558da6955f04f451e4aab87f20f642848aa590aa369254bcda717e60b8454b4aa38e26491254bcc8310aa36945c18aa710aa2a5c1ec82ff116a24041cb86cf19da287c4178cbf0fc2252a54bc3d91906183c2f68b83154e464c4b88a971afa14843114a9797062a9c17f8159019605cc41a8397187633b41e882b5045604f419a90568e3f0eec0de91a902f21c7a3bdc77b2765004600896ad065d2a464568a48951f181c40a4a8d916622d4445890115e52a1630a8a84943f1b3c50f882e950b1cbc068924723ce2d923f2c7e52491056e1ad811500e6056a540d4bd0d9a1e2493687870d3622b253ac231059e2bea525c127062d28de16f82fe946b10f49fe4a198cea112a504c3db138527de362878893ab56644ea87090dfa27ae3f987ef035d279e11b8146925324a42f386dd12b52796051811d0f4d26661bf83ef1b8125be30d86510335255611a823326d9166e366882f135249121d3c3e70b364fd41d387a6921702dc05e8024921319a43338a568b37012c7d9939b14ad14962f384cb89c24eca210c2e10f45107e0f481ae88370f6428443a7a9da295a190c90915ee0c845878321074e218c42f84cb0c022c545478b0527664fb40ce96c9102a1b9c50c8abb146a05cc30789f70bd6106c210841f0a5602b42cd890b1ec23a02265c85f10c60c841d3841b0842107c58a8a8f15c22c149d993ed0bd25b24373879f157615c44aa893d1412132a20ec6070ab61f4c097858c874f27ac42a8b0e86430e9c1908b1513ee242457b841d10ba2a3a20ec3d913ca242457b85ed106a108420f81730c1e174445d8859154e49245828a4b14ea0e348eb432186420f9c484841b08424ecc9f694330f3e2bdc55d8ae10bd21c3c2b88b0512a225cc20e8a8f13ee14d40ce899914311076484886515ed0c861f3852527664fb4a1986e70f3e130420e89090836108420f8af715c22c142b8852906422552292c4c11212106c210841f27664fcc9f6864b0dce286c20e879f15c215c44aa893d09962bdc28785250a262b0c9fb8aa4921b1834283459b8bd6106c20f896f0f4d1076484841d15a617bc558441d8bd217ac55743a7921a27ac1d3859b151e28dc540886313ce0f9c20e4a81955e219442e8ad711462b6a51bc5eb0c16106c20f89f70a56188c4b9893909961b9c9d98a8f13cf217458a459b827e27921d3c9eb121a0e9c2cd89e5833a28622cdc90d13d62a3c42e8863162a0f9c570841da8662c3a1d3c41d0842182c2cd8963117605cc0c583a713ce17ac2f68189146e27940668ac0946f2a8c55d8b152d920754582885f161d286e1f38607146e1e9c0258f6108a619c452b496f814625bc266490d921a24245408b1515ee286442e8a1a9503106c21089eb0c1617a450c8a81152615c2540c95112e6188c5048abb11462c144328a1b833a2a3a504c52b13ed27ae4848af6921b2424210841f02e62b1c309813f151a2a144b188771176062c1d3890d0bd217bc5408aef15620f64aab81b713d524260d18909151d281e11184150441279e210841d1435276e30b92b8828b184c0a249c7a476166a484ca9712122b5430c949f1575242654b8ad51212276c4e3949f0c2e2b1c4f3490992122a9456a8909010a282428e8a91140e15045674a0995aa2aac504949f0c2e2b1c5614acf8836107457a4a9793ee2c140cf8909159e14cc2918a9692c324d44b04af59e46455c92d914295d711b423786350012113a572c44f08512b8e03a91f295bf21bc99796cc95ab27dc0cf8909154a149c567ca19159e2a461f78a90959b1a841984a91819a2a42565cdab0f4d2b1e3098a8d24765aba484c19f12112b1610b8215095d2afe48f887d2762103255bc2ef1ad52a662ed85dd13bd286e50d895d0b35242650c890903462a3a548c41d083e18548f4818c92132b3c1f789f70c2a242420e841f019a539c45b88791522141c55d852311462c12548c41d083e145c2834909962a2a44287853d0a862a6455d8b0510b62422548cb1515722adc2fa86290bb6177454885f313be2aea548cab9162a2adc2fa862915ca2b3c304883502e6108420f85d111762a44a114a858c2605cc210841f15f22a1255bc8350bf6068c314860915c22b9454785f1027e0fbc55b4ab98c2e003a55bc1730842107c2e888bb03152a8e0c583ef151d2a164ae8a8c921320d40b9841b0842107c2f98909126e132c37681a315092a7e2fb8dc2953318545674a91819a27da0a2c1450b36258c45d94cc951b108420e813f0b352a2630d93868af30f54939428d83c20e3c1fe9511051a0aba2bbc5770b7e15e2543ca87019e032c5f04a8798ee) (q (ReplayFast.packedGroup 6 0x379e35e86c9035d3796290852b1ab929de2008a769bc715842da4de186f60dfc64e4ddf87c60b741394ddd87c605240a78193032219449d287df016a56ca6ecc55b283604b430d83e3257228bc2d8814f0326064432887df1bb202d4050933d2799368657a80e51b41376e32086350fb93766b2f88269bab504c5134dd18ab61eec4f584452da937363ef8f5a9a6f14c4290852b1a6d37260a781490fbe37226e5c0bb0ca137260a483e30ca204c405a81830bae02826e2c231059e35f26e1d1df26be46ea6cec61b01ba36744bc4dc1817636f601f87a69b5b04c401280b50f4d368699b81309b3f006c6cec56326d9363605d81bf04e135f61f194849aaf02d46ab4d7b8e2e1f6a61dc5e9187535e617a856c925f01ac4974ced8552318265fcaa9100532f625f86470c7e1ffa657c23105a609b2641c5210a56340a61dc5eb1ac52fee61d8bff10be2fea61dc85910aa2fe25f9cbfd10b2300a5c0cb8b10aa2e3258bcc0110aa300a586c7df07892c0e5c6885917112b0e5af863190ba2e32207c071004904464de81110c6618c420741dd83ba283c40ac803054d103e20782b10c6604444de96c9034630ec1ed96371b422fcc67683f3027a28f42f58d66881f26f43198111081e18c60d18b830c6236823cad3ed0c96209439c87868c635b24561440f8c6626f408893ed0c0e18c41ed879523ae0b6461d96c9102a5a6cadb815702f220ecb1b840f012e030c01e82d92bc51e5661d89bd0c660444b648607102a18c4b4d93d127da068c5c1825f0f2a2c341ed883b05c258dc2078b02961b2c5c6cf440f881e0e449a84b0387b60b84b1b880116051e564de86310c66044430393d12aee51cc17087948c6318cc3d389bd02224fb40d183db0c62475c191811d1876368431989bd07b60b64b1b96b517e632fcb738cec96072c0c9164af5802a002409846318c6230ec57a4b038eee442a57acb8315ea039c7e6479587b658dc1cb86cf11c918c64de82e1022326f45c181a3036e32bc0888633137a068c61d83db17060754b1f8795036e2c3431841118c6626f40888b83034606dc1588c3b05aa1e9c0518bf319062e043d24111937a068c5c18111195e06da088c9bd022259043194111823a26f40d18c3b0c662e0c08883f7036e32bcb5a81d52aee18c429a8bef197a5b9c6754631ad6a2fcc581919312e236342f48622822326f40d18631022232bc6d04111987618cc30389bd07b620ec0ea957727a22774b1c947d27da1c0c088813100160d2411e83c5267a0e3420496348c6330ec0738b8315ea26f40d18b0d0a9218c40748ff0995f32bc6d241118036044496c4caf90be368a61dc19d13792c365c08caf1b392b764018784937b18cc4de88a30c662b744de9391170634840cf8b0d057e30ea586cb0d1af128fe0f78a3e9af3359c6bf8bf3187602b428b956e9acb02b409193aa961f14f421c84a6937b368c4de8d2110c236924decda31a4218cc56e819f17064ea41628b0d161e32fc8c983c706fe26f2604c3e528652b7656e8da094431c4444493b50f72288256ecc090c66228c60486331706181c9d988850dce34844318d6518760afc6b38b0d17e635fc0568adc9acb18cc5c18d671876369429582bf079202b43258d7f280e250444f88dd2bba040c12a8c83018a08a4200873920c1355e05d80249a77226caee44cf8856133a661d69b0f4d32be2918d7899030f9cabb94330261292e2af8a4a98e7048c0b64c598f5a048ca4d4c53815a1bc412a4c398e2e1c140d74c099b42108e2118d20824b0e1c0de82ef024a29b2211c8651b45049621181e72b5e08cc092802497eb1cbc5b24bf187fa4ef25f0c6a3100d2f76b2c959a979b24e4a964ba3915a1e025a6c63926b1243e438890e91ab0f4411588d4965f0b74b424af595ea2f7258bcc8118722fc43228d64962b21640db4af786fa41d2266c939099927c616b8a9c8c67369c57b83cb152e2e0c31989f1162a215c58b8b09161a30ec5f98da5057e35fc58780cd133222dc8c98cbf11362454585840d1a920dcc1bd86cd2bea33b4a4f882f13021774467873704721b9258bc619293e2c2258ac9f115ee2e0c54b8d671876067c5868d7f162a2c3a4f8c63315ee2a5c4f88857161236942a0871305a65782587cbf329ce35fa507c83d243927c63198af7152e27c442b885b1ace36946d185f305a62fcc6b38b0d17060f8c6bf80cd0c2a12cc28b94e7116e22d444d88791152142c39485c9141e3524051808516165b34205811d02e1283e6bf8d49019a185428b8a0e961b0fbc5f949f1833e2a5a319caf7152e18cc58b8b0d190615045c183ed05722c3c6bf80cf10ae2fcc61d8da529ce2664435822b116e32fc39489f1113633b458583891a921b343bf88cf105d2c5e3198af7152e2c346418b0f0e262e0c15c8d7f019e215c6d28bf3248e22dc44d8b0b1a922c4e16e9244961f1864a4f4b0b810a562a319ca9715ee2c2c5864321864218ca439c32110e5001e1908006921f0c844874871864221c2436c32110d92c2e587819f1ace2c2c5c18b13174631cc60494e7162b4f6ca964b13970635fc4f68c3a962308cc0a34b0f9ace067c64180e716162e0c15c8bf31afe2bd428b8615292202146a482dd0a863f2a586cb0915ed2c2e1f783ed17452c2642d8da295470b7c5514b0587ae) (ReplayFast.packedGroup 6 0x38b42564677905e19dc4184e2d80865aca425cc39109538467168d949a7b01bc032822499b718d469e4cb3a21a2f748b9875122ed2f763a5875d22e92f662f38a818dba1c7250fd1c9251616da481d1df0b6117f605d85fd0c0e2724708871f872e32122fec0bb07ae58fc05d85fd146e1c7c1c98a1e8e3f02ec2fe819d0e3e2a8c36682df146e0f5c71a8417150252f493683bb077a0fa428787e1134609cc3c080a3030205e45ee92e9281a156c2f3849f0c1208940e889030bda17ac5ec8cb30fca336a481c903175a317c3f28c50920738bc5f38bb1177e2f6c067837705ce2b64481834495771e1c54e87428e3f02ec2fe82df1c620e4c38f8aba9c6302ec2fe82df033a0f5c30f8e3523ae105c07383bb1ad2151471b812d1c62023403580671c3a268c2db4e378c3e02ec2fe82df07ae38d420b83bb1ad215148eb86cf1c3a37f43c38a9d13461d0c94388289c6b0e5c05d4e318c02156c2a28b3702f2162c9c791989c5f183c4618aa68d1749b43454ddf90b233e22fec0bb0bfa0e4c6ee871f0e79289e80c90f502c641722fec0bb1bbe17f46ee80bb2cca03a451383d705fe38aa716c8591b3538ae1cb91c12aa61b4cacd86778cee27aa714ce15017117f630f854b0a5e17f26efc0bb07ae58fc6adc0bb1bba356c30f8549033a03a40738dde9c17216415e8c949bbb0b6c05d4d7d846a009425e80a08bfb06741eb82db2c7e03a4073861f0bfa021470583d705fe0e5c20b83bb1afa497404680691c5243cc7ec8ddd225938a6714885919f20ddc6654e29950e33d4a588fc29c173c0476c8ddd1e5117f607487b70bfa2a1c7f84ddfa2163fbc8b68ddd8eaa2a1a6ecd0311e46058483f4bdd87ae0bfc8e095530da62f726eac9eb105d19ce139867304d9372692a96049b43283c702459183da054c2c84d9d8bc659dc1e240a1804a355c0504d61819a31f212dc9eb2726552205dc25b0176559c5614b2f8d8e2cba634c91f081902ee12d956701752f8e06780cb17c502ee05d861f0b992c4e16e95008a0b31a442a8c668177096cab385050176096c2bac7132b21141605d861f0a0a06946ec87f31ba9141630f81a50176096c3d8923901821c4c30d82dd2ca2521c6d08dc9033502eea3d825b1b3a0f8c30d825b0176156c300812d162637644d18ddd13d62a2411a94131306377c0bc84270b161b34248877e817702ec655825b1ac2320c6858d351a2a183468e87b3079e12cc36782dd0c36048c311897112e625dc4cb8951136a15dc2ba8845099210b42a786e71a0236343c0872915b2141406284551b9216ca6fec70d0c6e18d416e8aa91bf92c4e300855b0e1a1f242c6858902f210fc90395788177096cab3885d04b602ec38980c1162655ec6654b1390ba02ec12d87b1192a362c1e380cf07da0ae4389837f081a246c44d8b0b1626355205dd47b04b602ec6cecab7039234c61ca8a1e817721746658d8b1aea02ec1ff84011c1502ee1f1885d1996362c30d8d7504b634c43fb89a30fde382c11882d3185226540c080bb2986367431b86cf0fa938960918623061221f44be4e0b99f20dd41f583c70c1a17ac2958c95057236d6206891d129e188a698c85d1b1618346ec885d19960dfc30d85eb0a56096c6cd81230c4625d44548ac902da355409986cd033620bc1c78e0a84b7096c5af8d2d90ca2e2212dc25b28fa3022682cd2d10c6219442e8db4981338941d1c86510ba36e212dc3a31c460e8c12d8c091c490e8e43188651b6e2174432825b181236e212dc25b1c46096c30f85491c4a4ecc37393ed0f3e181c4e48a1b1a0a356c68a8d1d1a1618343118973127225445688ded1a01096e43188651b6e21744328db92aee21946638d8510ba36e46b88d951876356c1e3860d27da4ecc3cf86e706fe048c311897312ea25f447989391152247c12d94df02e20e8c07b840c9a5b34b442f88591a6134b669588551a59389669788591a69388e697885f1a6531867118c611785388e06680cf173d388625280430959387e3c387850d6e22b270ec2dd2bc1386e5b98e198a262dea70bc6a10d2a12b270ac55b0b6201d495c4e1387d62efa6e8c2b918f9373630684b30a26141a630c0cb18c123864708d3f8fe637425b7c3e50baa15844268d7b12b519b633686d48a5f148429785351a7d2db63ed87930b6102e66e680b90049147e5b6851f0a262dba5b6cb750a522db268dc3832bbd346603691d8999f3e0c79580eb1fe932a68e4822299371c1484b8a56992f1b84b404a059936281464b8cce9937281464d4ca782a6052c0124ca1837a0b748c84c7b98f603345d54c9b87060dfc64d4c978702325a3d4c7a9194e34c43d98d188f53346c65487a91941384630387f313912ade1c48ab69c1f158c9f44e0d87c60f14aa482310e85382e517861b07c6065c0c885b71c0e16d403885e30ac2355c17d8183078a08c46d04e098c1a2dea703c5d521312c9e58f8b2510ae2c9a502c37d1409381638c8707035d37366e680249c0717b42f48b7c9bab186c302855b1bb237546e84e018f62039a6fec7430f0137ee3fd87f924f937e625d82749bef08c4167826c9beb196ca364df39a2a033c6354def8f5215d26adc5350a4214ac6ad4ded88ca1b04252431580560c526e5c0b51b9537ae29885211a8512d62ea8563096937a690c803f0955))) (q (ReplayFast.packedGroup 6 0x367631193fb1b2d0b2e68a8d0b01760b2c5618d3518d627b46134d97815a0ad4aee42cb9a16345430685eb0c4625cc49c80bb16be4ecc37382cb184d319642f8c648b8f17ac44b889b127225dc26885c70c45308e4318c489143048c45046ed988e1bb46254c07984631941618c0698470af415a8c2296a75a846354b3396a6144c5aa4b0d8f3a1f2c0d7423b897a08ea548c2c516660afc606481989aa4d1a022c1cf009201143d344d5807a36f21fdc21f209a0892043c3fb09aa02ec0438b0c87f70fecb3280ba89ab02ec1fd9665010e17f20f6c23103d90fee05d84d51522206404383fb191b2bb45c043fb817613545488819010e0fec5c04bfb968a2ca40688b7a87f702ec04384d517f60fecb5883d705be0bfc62ed1c10fc22ca45a487e516a12fee05d84d50c3e0b7c1eb8509072e1b3c1dd882f1ad2268c2a28e1c87f7021c05d84d515220fec40c8b80961b2a3c5c04a919522568c05d4a91817613540438e6d151e2e0404384d501760b7c1eb82ff2d622ca45bf8b4911922d42453c8a7168928b689b917c93272d040688b7691eb010c22948a796f6491c594471988ca1af416846a7a7262c3226ac0bb010e067426a947d160518ee45388a912a225d49d386228bfb2e2442f8b8a89ab13545a2450d9aae05e49e944d597122dec5948a8516e50b463f986a684bb481ca52826e8173242436a4087810e02e43d880bb07ae02e4516839105a258dc11883f9010e17f47368a8f017e161418f87292442231c12e86d11bfa200c41e83c505ca4e4c28684d50ede109403885b689ab1354256450d846257341079283195d13560628373046211546f28b171cbe183c26a89710c4513564cb8e590a1a338a12ec0c51a6e2c5c72f860f0c4625c48c989972492338c7338cdc817f522c11881f703c632bcae98d572cd622b2043c087017602e451683f905a208c42fe83d72c6e02fc1c884d50c7648e406094b31bee00ac12e91fb1cb518ee1eb823107f2367430d819112f259ac2da91b12bca0c7a26ac3d705a208c405f892107f213542c28e550d3e07dcb358e61035d021e30f8549017602e438c8087033a0fe411883d7244218ec96a83c50ada00ac4c986890e3a37dc33895e68c7728b41c883d705a258dc72d408781760f5c05c83f905a208c404395cd1c960232043c0b901761c6416883f91b860f5cb1b8a2d072208c473692211cb60f142b689930c761a2404387b68e330f5c1688a2d09aa161434f81f71cc21cea297d3d51aa5126e7e680f31e050b6e3978db6818f217c42a8db88173031c05d82db0a5e356c73680e707ae58dca3e85fd2472030405c83bb1eb62fec71a8a9104ea0224ad040b9818e48e408e80c101760b6c2978d5b1cda039c23b83d72c6e51f426085fd047e187c20b837307222fec30780e91ac238d45488c5d297204b421c81270bba4cf405c967f04ba119c044871909564a7c10285b70266062445a88a902d2126c6cb88f498bb48e46ee8719152252e40968127253e38a2548ca910bd23704717813d191a31726eec0c10a9609c26adc71329fd14be063852f1cda039c05d82db07ae35a40608ad50776105c2a5c20f2b4114be73680bb07ae0b6cb1b80c70bfa03a4297861f0a96039ca3e80c1166e2fec6b0958f1fe23f2c7d28755027a33d247acc8d1c16322a063c0bb07ae3774b1b8e6d11ea17f40638d5b151e1b4473287869b2f3b4407b82811e8d15361408c8e891f04f41f98a3c818f39b40738e6d017623d42fe861f0a9a2a3c58b8e5f07ae3774b1b8d371cd6563c2a2807b0c1e1d141eb8405047e1e1c354821b0426081c20b90c50776392c136808d014605e40358d97018e31b416388eb0c46480c4bb9461126a123a735c61f0a8a39ba6e0ce2f2d8a28f22a6c5fd1a6e39b473580e70c3e153405d88f51bba34dc7368405047e39c46e0808d00d601a46b08ff11f963fa47e1875524d139ae5fd8e5f1c5e39aa738c61f0a9a39be6ee8d372d4d39b60ce80ba9cd732346494e4990b236ea63cce490b6d2f8e5f18c79019a2ea2734cbfd10be3002733c60d2709315e36381ae931f35d442a8d7291eb377405d83d72c6e263a444c8f51111263e39485fd017606740748a8f162e397c6f2898e98ab1a7455d498f8c1e188c71789712326265c9248c55131e315a732c50f162e397c3078e2f0c4625c48c98e63a492317a730c2352a5531563078c549cbf17b42f58d749cbb48bcad64c55954e492462a4d97954e032c57940c79f96434482d9017120a441406380370217042c0294c8d90aa217c6464d919f9e3c140758f6e95232a4442a885f1b2512d62db85b1182a156c25a4a919b2e21646c841ed83da2a441e24e5b87f20b4411883d705f646d418f945f2ccd1f5e11881e31552355cb3587d69cab16140f180b89ca701b48ed4a9185ee07bc54846d98ab61b62728c5d3258d393eaa896d49c9b3f6487980f11e1d392e0df95a89c9315843ff4e478ab63914721808c9c8b010c01f858a9c87019c03593869c8306c423286c1095538fe2ea85d31c0e4dbc2d94a7b829629ea336c2250cda087271eca1f044138ee0e082209c73139c138484b8fde212a6b0ce390196358271ccbe7019e2eb23dbc61f0f6e354271bcf231efe03dc8854e358a4214d46c24e31907a38144ca484b8fe620844254e2d894a) (q (ReplayFast.packedGroup 6 0x267c32587390d6e0b5ca0b85450f0d267e4ea80ad0bd64ecc3738645280e24e44cf49d58bd62deca24860d13aa2dfc311897327664fb4325893912a21b9c3cf8ad1282e2daa72ac8f91c16021c01185eb162a275461a8c370c1a188c4b993b327da192c49c89510dce1e7c5689417185523e601181db1c162b0c0438e291caa17ac311860d061e23e272ac61f0b9a25cc4be8939123e24fc7248d351c9733e41bd96169c932174a968d149c53309c42e8c4a9c1706740ed499f92e6267a639c37718e524fe0a88018927b325c70584be91f3183468a48f78ac2495a0edc61f034a076c01188f71cd259045f948f780460fe40ed8087083617ac58b83db23ae4ecc9f683730dce1c2437e879f173a2ca429580ad005a0e445df8bb1008a0b9c1e68a0917d6048c18688f711f224f449f95d89c470f541c8959683b7187c0ed81a49c33309c4328c4698470b5c39c94ce962b308c61341db83b6172e4d38022891f187c58a41db891e008c1fc8087018e0f6c16a959707224ecc9f681d926b606c43df92d503b64884a9f44d1ac96031a247c0231c523864011852b0c1e021c2f5848f07b6475c9d993ed0dce1c2437e8e49015a388c1c880451412188c4b88973232624e44a8924909a233dc67385cb1939282616c83f90362282439c86bb04420aa41538065256608dc13a87a69c930b64295860f010e17ac3118971232649244e58c1c9c470b644e5448f80460b6470c852b0bd6272c2478d049c33187c0d28e190bfa008cb208b029c33008c70c85eb1c4638a61fc841a85ff0f6417f4e238c1e2e041ed91d70c4625c48c9924907162d4270dc1e1044513ee0f093df06d204cc27d84069c270ff49394a0983ca282235cc7390d71382e11c82a69bcb078406bc0d720a1322e01581ec98b32f2442e8c02981f0e2484d4baf86f62eba464ce2310c621946db46459b12218c68a45cb8b9631622e3c60f119102ee0628bdc8047191463886450176008c6478529010e2d1460780ad0de20b0c2e38103033a3582011c0bb1bca008c0ea83db0c8a322c63f8c51033a2eb430788c9005a317a011c645004637f664a8859191d008e32280bb1bfa02ec3228c9507b22d140438c0f015a3794218860f0046317c92488b3127254b463e40238bd60bfc158802311d231b26fec19d175937963228c710bd619146ee80bb1b860f6c5a2852b033a2eb4307862312e2464c0168e629bbb324c42f8c8e9b87324c42a8c948c8b191405d86210c3e06746e18ddd0a92039c6b08fee9bbb19142f58087185e02ec6e182b5033a18842de8bdb0c862414051807b05c2039cad04dc38bd62dca322c64516e602ec6f28e2f1b8536f60ce8e689b3b311c42f8c488c8b02ec6de8ddd0c8a06745f3852b0c1a36726eec43101760674b58862312e2464c4534dbd810e2cd42958e2f1b79370e0ce8bda9b831bd46dc4b1598962c546234dbd833a2e726dacb810c8a47aa54dc13d06fa2a6a6cbccf510be33da6adccc710be332269bcd7110b235d2063c0c71c9236da691c5131b15341667c885519ed170e664885519950cbe0e8832e8047008c2e14c8b8f8e1e749db83930c7a1b3c3f9882891d31fdc1c694bc8ab321546c542838ab223a2140cc8b05063f2c1408fc28d731ae43c3451f8a56147a645d11121ca09fc7f84bfb9ac22fea425c3e51095314e69b8f7281431f7c0504b6f8ab62dba092c3e30249301e1618c5294d320d453444278bc2109a548ca91180d320e16e8d5a97bb144c73343258ec62f7218ac325062915e61fb857898d334146914c65981248da1adc35b1cad2e9e1f78e12962b1d1458a4b33810e0442583c49524b527e611889f894230ff450849c587fa271252ec67514b9273636d89cc884f175c21343a985ae0ea24b5c401160d243e309896a91870fb41f78bac917f0fb41f78ba6817702ec218cde51c350c3e42e8d8a85e7320c59942cb87c20ce4426413b8a26344205dc0bb059621741798c94817702ec218885d027635d460188c31b1504ee432886318ca31a4632813b13aa30ec307862312e225f48c9891f248e0fb4abb95671972243c61a413b9ae24fcc2f5860f07da365430393ed276628f471786231b521e7c373813b12e625d44be8cc711e624e44a888a9123e0dfc1e3812315a210342bb830f02e20acc45f4c69816217ac431860f0c4625c48c992471b1131965ed8c0117fa17ac6328a4d0c4531961f6897d123e55dcab38bb1173a243e1bf83c713f510c648784311a15230e2f5860f1186491a218c5eb0c1e10c4311490f81762f2212dc7f704b510c64b89193248e3452217c431085e243a4a2c86310ca322a46dcc6518cd02ee16582f310ba3254165885d05e60fb46ba8d8b0176312c1e482b311b6332c1bf840d1236226c6cb8ac291b721741f6861f0b9a0bf443f8ac306f6365ca86949c90ff332c55b8cf885e721fc6388c7d0bd618343118973127202ec9d98c0f05e62d1243fc2cb10ca0fb446d80b11aba35c430689d51876188c4be891f017655dc6178b7310fe32d246dc2cb07da218c30380bb27661b9c4a28da911b630d45bd8cb9079208ac15980ad06fe511c12a48db8bd60fb43068c69079208ac1598db5015a236c6cb4db596920dfc6da4c6987da2cd460b82b90c460dfc1e38c6912f925166c48c231716365c0568945112d) (ReplayFast.packedGroup 6 0x25cc20282f119f2050456182b9019e1034486839b07420e7ca3c834685e30fb442e8d8b1b4e17ac305862312fa247c4bb889b0c3e10142e68ac30572538c206807b078e1b3c1c782dd296a332a09dc85d0bd6348c48740218046008417882f30c0e0f9c9f68423119236a4a19879f0656329468b812302764b3a179c02118120bc60ce802100460bc430383e727da1e7c08882f3119234bca198da9065714a43ce42f38a3e008c178811127da1e7c1f396b50bd6188c4b8897323262544268957703aa0cac2f5948f07ea58fc17944d180465ad4734948f24920fd46cb84d11bb91eb64a884d28f3b34742c88caa86572ec42698bea85e731fc2698c5085e30bc42958b0285e3187c63283d917e6008c555813f018e17ac51e83f52c7e37f2174cd8510b2362a092c141027e2eca010c5eb0046008409282f1033a500417495770f390ba60118021024a0bc40ce94010bd60cac4de87ad05e6188c4b98975127222a417447ad8bd61e767148ac30a56188c4b989391c9234d2195c02300420494178819d280217ac088832b27664fb49f986e70f3e1eb417986230f3a25cc5a3893911f11e763cf85eb0c4625cc49c895109a61e745ab47ad965a304460f852b0b210cae0118021024a0bc40ce94010bd638a465583cd158614ac056862312e6235c2e58d350dea0caa178c021024a51ec011811107b25ad4469957707a60e4c18587ad144223142958c5316522d4417886cd13ae04fc1f988b316fe26d4aea89b924f1234e469830b0c9618d402286b707b20e5c170959711c9234e011811107b25ad418588c50a56317462948c58f5a28842f5862312e225cc8c988d7072e565c4f382f115f62eb23d6c5eb173a2cd44ea8c1c86170f6401642f1965256545a241258042008c09282f1033a500458a93b30dce17ac30f830a865731ac5a993e48617512c29580ad0c4625cc49c94071a290bc6010861f034a008cb5a812527661bf49f683e70bd6044419582f112ce0ce43d6852b0c4625c48c982e1072200b435d91d710020c2c4f3922d056a2eb23d6c96702220f9c5948b7f139e144a178c023024a0f9c9d9811106565ad438493ed0bd62314295862312e6254417887db0f2200b40ac9645193a1eb467342f18046049408888c50a5617acb5a862312e223f48c993b30e1201141f3832b005a234c4f38bb1175a0bc45df48d3a7661bf450493ec918b008c09283e702220cac5948b490e6a144e0168b50865717ac6008b8b027e14ac7178a3d19260fcc8eb838b19ed0c864b984310c450c2e5ce8c37139e3072092c61f0b9a067430f85cd15820f6458b813f0bd62e046da852b1b8628f416c83f32c6e3412010d5671492144c011819d2802297c0108cab03920494698402187c634d411f85eb079e2b0c295862312e625d4479893912a222a405a8d1d0c020084668814106ee0b9cad6816d023a060c0518d15280e259442188c5061502d63d984d2804302ac0108ac281570b4c05a40219a2a17ac295862312e626d44b8899707c634d46358df311a6008439487311a022c4c05586e715e102d61ff83e3046202d218ac3dd07fe0e2417793a12b760cacaa481cb062a10241904a5f9562347a524c5132ace187c0ce85cc8a27559c2894a218bd6300c67c8b8d13ab04fc1f9852b1479144e01196b50c3e2a5c4ea8c591a2a17ac289862312e2464cb0e8ac293ab0f8c01189d52c7e008c4ea8a3702b25ad42188bfb01ce17ac31189712326279c5df81411f4d279e924962d291d275e3e6883093ab5ad458b89d71b4e27546c549d7962e5ad455288551b1227562f585130c4625c48c9961d170127165488b2a93030e1cade493f85863092178c1410fce0bc2443c141027e2c723d6c7ad09a521ce11b8e128aaf0f241e38c16899f0f9c8288c230472270a22ec2ef070e06f41948f752711107e0de8df686432c447da42e987ce32ac668814106ee27540b692410f8a047437387a70b1e028c267412587c60bbc1c483ff2a92072c0929541107a107a055cc6b0c0217ac295862312ee25c44cb8973151634546f98bdd004237343998d0108ba1b3c1908ad90146029c055818310e604742ab82e90272221a47cc0ad29be327a3cecc1f015a537c68645cb871e0b5c0f08a7f13ae41444f3961a83db37144eb89f8816b02d4507870d115a200cad240b585a608c41ff83e314be265405a81ed078a0a9406f8a488b23048c967441d900a1e9a20dc27304e20efc11981bf028e0daa0edc771276506ae0a0814b827e2efa011c41b03b6008c05881ab10ba21946ba8d710c0e0f9c51093ed286636a4617879f1876358c65a837f024610740a58cdd067a23cc48b949d16e51076325873903de2dcc38c8c531a7218ec56441ab83b6106c685414b87d63372095c7f707fa0f7c1c489c505de1e74607859125aa06bc0a58981035604ac012832b046e0c5220dc5cb0836076c6b9885f1ae1106e218802307f2106c0ce802303b635cc42a8d75010e2f6c9f693b30c1e1bf438488f9083a188a47cc2d912e2464c92489cb19b9107661d841d008a28223e3cd2d16b5076e218861f03b623e47058c651076021c30d802308022b449f693b30c0e0f9c3e187c70f7207644f989e1285a24fc17d4ad191f2382c46449d599a234746398caa933f0b5caa748f99c16008c30f88f91caa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x370a431c8b10fd91416282894511b5141601095850a0a218c51040a9833a02a20f3c7ed18f902a605481e718d5292632096008f371e6c17d49f7a8fa00823fbc7f72c6925deb64802090ff087c53e94f68153079c054819d19551b1636295268f5f14fc4fb45759812180c524457388ea20ba219c7e716a102a60ce80a887c314840678abd0fd902a601080a907c2180caab8a4910fd02a601081e715862a5c3198d350bda18141ef861f0b9a302468a8df30fda25dc44d857516a602a45858d1d298e3402054c5511a2a14846f98d350bda1fb44bb889b12e6254446b8e2916a608ac1e88b0b0206028c0548183023a4b3c2b988430f5e10cc84a8250952f34d42f6860507be2b0c30f85cd1812021c55b8e2916a6334411583f11a2a37cc29087ed12e225dc46f889b05122c2c081810503a23404051807b072a1b3c11195cb2aa52a463978d1490ff21fc0104a8d95c2209a541c5e51a9919ee0e2867a94ff0f84a3e87412aae3672530c5310c450c563e6831494bf21946634a499b52302251ec85d1929288642e8c9092870f8443f42db85b63622327cd8b0e5e36e20f3c64f03ce101413e88c890ff555c464464f83ce2a0a318c7f12c1518b642e8cca89771fb44a18ae883cf21940f343a38f9a04bc316424f823a48e20f3c1e7080a008456187411691079e127885d080a187c0f38c651412331a0f3c02111460084199861f192a21fc66582b9152e0e2417783a312e625dc4a8889b14c2366c2f4855107be18146c580cf0c9e2c2c0518d550306079c29f811d137615cc25d939c8747362c3f685e92886366a127c24f1a5a09f4318424f90ba093c66383a3141336a43018020849f093c455827d189d22ae01087411929093e1278ccb04fb228c010424f87da00843a0827d12ea25f4454891f049e101467c837b02825274ad68e2919063552127c405166638a41278cf884fb00845048741057233e41bd8141144218842f48d9b04fa539404295ad014622aa510c7410fda362a504c741080a26f45768d9b0bd21fb4187427d9aaa531c6cd418782e604f4546818704fe09f49e0441987de10624fdc3f52715203617383f11019279e1d992ca93af5aec79149d58096113a4dcd50f2d65263e03a815692cb44d481b81671e611f3e34d81ae8e2f1c5c3e78a56928f0e148f94913876632b2452d40b0b1520e645285bf1071243e9df92a6921b1ed415448f987062202473c37f234e0bc2472c3fd1bc901161f3860727760112469c25f26a107260e49246918b1b2c0e0822690fb14549ca48518b6e381c4e8895a8f5b18543cec0d117e91cd648982a48e3f586466246b18aa237ba0e1d3d903861ee431e86b727520e5c17096150d461c7a322c3fd03c20e3c204967485a31b3c4cf88ad03ca0b422f5c5f50b1914ae361870d0f1114a6110851fa78a4ce2269c7c10c790f4e1e9846c89a358449158788886312cc06785170c22239a211d4fd0731107eb35896a87cb0f9438b866910a10f761f2871715510f4e5338384874348846d6439f84620ff46bc439b8d7e080c91343858d3a0d1e8ef82a886570f3c559432187ba107a183c663060d02ee0a0813f176902c6b4d95b702ad008601080b11ae202ec4328d0a817702c40108d710046359c69b885f1ae607546b193ed2aee1e7c65a8b73024614d496740b1804202ec2f68d7518764fcc1908021017617b46ba8c3b27e635cc1f380231ace16fc5ed813f0656337401680b086570fcc3f3923c817700841a38607110a30bc1f3884d0f3e008c6b380bb064206746d493f31a1632d46b1837f0246134c4ac891f10fa04ec19e8c710b96337205dc3470c0e0f9c426879f004600846b38bdb0176342c05896af1b524fcc4598cb50f5a358a05dc0210046359c195802117b60d1c1f3860712b620ec0118d671ae62dcc05d8cb512ce358c4e78cdd0f4615e41c282d90ef24b9463880cb252d02ee01083471ae6008c6b38bdb07ce1cd405d4347804235d442e8d0b131e008c6b3819d06572dcc1ec860b17b604fc1958cb507a631c42188e2e865702ec1f987e5147a1f848e08c528643067405842f38dce2c0205dc02d19b90086011802101762194202861f08462324632860707ce4fb46d494330f3e331c6ca81230a3e4b3a178c37f078e103205dc0bb05e64fccabb93ed0f3e4ecc3738607110a17ac01181110c160c842f5893912a20bc4a0380a30f4e04749f58c37015a2dfa179c0bb27661b9c30388850042218c20280230c3e369458a82f3065614aca25432b8c1610142f5862312e624e4a03864485e702b4a2542f19972134c6bb424f86f604ea0e4d19502770f241f689fa8177008420280bb0a562b0a05dc02110ba008c6d3813b1806182c20285eb0c4625f448f80bb1c52093c64a81c91c962b0a127c021080a008c42e8da70276300c05d8e29079217ac305862312fa247c4bb889b12e6254446b8971128e218c1f682b3045610341bf837b199633e45308ac31b3602b4083824f02ca35b4a3b878b0d61072630f84050b96173205dc5eb10ba369c305862312e62544179897111fa265c6c582f1192a072420080ab05a608c46658cf905ce0fac0a0834303a20a9c152872901750bce1f1837f06f6332c67c845d14c2366a178c3ed10ba362c2598da70bd6182c311897d123e25c447e899711be) (ReplayFast.packedGroup 6 0x166c3d080e71bd62fec7e38377177e335c04289048297144c15a83d92d920b840168623072e06742c9815901ce2fec7e38f9f06ee052a311c19d23d62c5c68282b502e60fd455380cb05ce22cc6a58dff277204f471345198c162982289c513004110ce2198b8a8a27228c561819d1652229c45a9193115225c40108b811586188c28785190a2618cc4748b5106ee04f42e3816f16fe01ec56b451397021b343028ac307b238242c98513023a048c0c18b7f017a02dc5258439004a53a4234937e8a272b0cb7385128c47382431185ed1719146628c8b6a95a30b84aa74ac1954e032c1fa890e957b03340c4c1031dd6062255bc06702ad152e07382df004203042a58ad49567283c31e4ab183922d02555c2d32375251659c8945163d2a961e3956a86731b1c19c4a838b8e33d253fcddf19e927ee64e89fd176119de39b867689a313448a14859998e2164665436b86d60db41d981e9004d1e763ce91e713f5293621f94e8947b34cc3f38cd08c5b18b4655436186c24e7a51dc5e904cd28ae63583f119a11ac62f886b092a718544a948f7ad3e2d4a322c6390c89070e9c881c2816b17c405a48c9919257c242ac3ef10a91e6e3f788f6823304643cd4a2587c648e40c1860125e209b2511c5e91c491f5e15087d683bb0ff40ee44e389c628ea504cde9026118ee2f4863a817f0f8c05f40e1907a03824e7c37905ce3f7ca4049bbace2089a4d5ca7d175926a61ed89dd2c72213c38186bd1ba9015e02b95ed04965bca02bd0c900ae44524c2d0dd2292035483c46ef8dde35d24a1c3e727661c0c4e148db9aee1ecc65c485587ea31aa0c7c2e706f2063a28cc51916f51f2e350931c8d8b18d436246e5913a1b92376c6ed185d1ef648581828f5f273c5a547a58d9653223d1c06d2b0d1e863078a4c8e8350c43bf473d83c6088a2bcca2b023515d6adb87a6851f347442e8d9a80230a3c17e80110c3e388c0d2429d9a0221746aa428f80420bf4008873d01be03742bc840107be1814a53819d137625e451581910306046c2f1856514460a7414785750f0a13ac4cf473d80421cf42bc82fd0022067416b8574861f0c3c68a473d804215e41ca85790e820bf400884010e7a55d43e587bd0f1f200c1558c2311391cf6200873d18110ea61188ca10e020ea23a8c48122bd1d2e04388268e173cd477885971e41126eaf9849b2d4d0a7620080dd01be0a74512468d85520a94349889c8c9f1194a8f457980420bf400885790c3e561471185cc8c4314fc35c83610f5e2b7211cc2390555187683f859722ad16fea538a228af30bf40088e230c3e31a44a1802088430e1cb0d43d5ab3e0f543a5875122f10f568c0875d22f50e4e8a8859720f10cbe0f286c104490ba663c85b283974abc0ef41c5846e3d6a043c6390c6a201a008c8db010e079c05481cb038a1e8c1588a090042164c008842117e62c0c1fa948f0196123c2bc88b704561f84471832f0511071646d81cb0152079c04382e90b26008430280e70c3e18741c983d505c21b3c28483bd105e4b04acd87870f02071437f84d90f2e1a8c7e242e99412164c0ac82e88af304fc1fa833b247a38442df94c7147a1eda174cbf31606032c09f82e901d2039c4318fab0bda193a2acc1671de10cde4c28ef08397021c46d83d50b26072c19b802d018d0cde010860307aa213c38182cb109a51f44b3883b07ee0bbc0f4857915061a3412f823d13561e9c00992b48397021c0f380a911b6072c1fa948f116e238c2c981590ab2200468280c707ea2e0406583912b460b848f5822b056a0a240e883368ab302a4043859302b2236c0e58977010e04fc0f380a901ce3e9c06880cb0f1e217c5bb41cb80422c5cb648e6880230bbc1c981cb07ee0f5491c954908120042282c6d3044d021e08880870a090ce63858788866b15646c440939b3621546cc408791b6079c04981e70152008cb6480e7066a323401196c9010e0ce43108aed23d62b4c321433581ce008cb6480870f42380c5c083932d922e0407380870c1e05cc5c6883517f62dec4538b35232608ac1e889710c4614645b588e90b362d447ed82b106691e8601196c9067217b42f48d9a8673183ca9d919312e222dc47180cb2d920fd40b98a3d0fda38bc28785591b120e4c19c88351a8630d4474822b056a0f4467183351fb50ce6b648c331a820ce436694bd0e5226a43bf4339856a4a9a049c0870126031c5818aed091e0ba415b85210f4238ba049c0230c0a1d0453f85fd27a24fb438183390456032c15a83f50c1e54ec45b88e30512074495383d5154a18843d29491014601ec04283910306024c19386c104452a96307953b232625c471787ed0ea6361254bd19b035d29f65f3872f17f9141646d81e7015229f42828a968f0b1e143c386b706c114160438b9d16520ad401187410a0a0f545f383e1010a2f5436782e1005a38ac29f8a9c952f008c3a08bf28a0b2bb42824a7d91b602a473480a900465b2458b4a3d8a6238ba510c3892cad25160688b5491571b0c41347a18bda17a46c9478f950e03445ba45058bda17a45f442eb8f42154c3f182eb0f1d08ee11d81ae83cf314428288db015222ac4a28bad07aa00b45a285ed18be27f48c9897103cd218e431961c915722ac2824945941237f246dc0a928f522c651e8c6a8a0b14146ee80212d92)) (q (ReplayFast.packedGroup 6 0x8c41fe8a0f10060b4c11883fd141e2aac0f78c8b115a09ba0a5cc392ba5031e15f82c5173502a66308944804708c41eb8da10b75008663d80cf01962f92008c61f004600840088c09119255dc52f8caa802309f40108023002218b2010c01102d60544010814b00460f6cb1f80a8804305440b583db2c7e05440b581d5018e008c0f380210a6a32ec2f48e2e804300840118cc682d700840118d5a82a300840118858804325dc0088021033a052a010c0c7004600842e1818502a2305c51b8b33154627ec09f8cb1116a0214454824f02d5054601185c302a2269c0f34151847e008c06385c3056a08ac55383f501962b0445b872911c60a240e882e1072e1b3c43f8ad08297008c5d840c79692008e0638023029638644fb8c088297008c30f80c711923024010814b10ca2d7c29a83e727da4ecca1980270f3e34742c88123137a18ec35f81e902a233441bb8ac902e2340403d864e82a30e3c0a887f68297008c0638c09079a187c464814b07ce4fb4a19879f04aa17a4091828f057e0a744be87ed1b090a761bf8abe851f008c0638d2e83d3031ca3d416d8d320db20a5c0c700461f1a063c14b02da0084a3e819d173a031c0a581d502da0084a3e8c370bd20bf40228b3507b6008c2e3963f03d2301460d85351c5d05b60a593ed0f3e031c0ea802305fa08fc022816d004227740ce81e9051e2ff429a8bbf17d60ddc09185910c76044456487f323822f52147c0c702960bf411f8045004207a44ee86bf07b658fc1cb816d03aa0a3c29a829d0bd2171c7178c5e853b0b0c0b98c7f19ce2a9c1fa8ac105ce0ddc459874d1cea352a147c0c702960bf411f8045004207a40118a83051d07a64ee86bf072e06741fb87f503d20dacb468a0700ce0bd426a925d1352055a147c0c70296075412ac0231b2905b617e814b047e01149f6879f018e07541ed8b7f024600844ee8397033a58fc35f8b290b8e2d445a283f70fea07a41fa836b044628ec03384d5170626a4046414b80462c0c010819d17e6183c0a5848f2472593c08e96e714fd052e0118b031c6a008c0638397033a2fcc1ec963f1bfa0fd458182b5154e22dc47180cb04560a240e8823f0c1e008430289050c8601ec04280a30f6e060c36982232816290a063c0231b7a008c0a580c707b60084301884d0f3e51f46ce83cd109e1c0c0c282d52b2e58dc1b98d9705ce27f42e3813d07e622cc45b88b511e6226c4548901061a04743d380a309de13ac0118d9705ce031c010947d1b3a17f40b6853510be0b0c57c81071b32416c6a9807b1c8205620b6cdb71b2a282cad68943022237b46a8414b804637746de8023018e0f6c2fe802128fa367415a822b079a213c3738aa701960fd456088b3116e22d446b88f311c622a412a8289014607443d3811d0296008c16d414b8c1e008c06383db0042180c426879f28fa36741e68381061a5b9c0b682e51b2e04cc1fb838b06cd008e13e802281275204aaa8cd08047024c187802301260a3c09180210bd2187c2e68ac30296148430687ed12e225d48c988a90f620b5c3678e29079a0a74922853f0c421bfc3c38645066a0b9c1bb89fd18e6288c0b88c59026605040da807b080218cc11082a32bed0a760918ac3053a2b24042837306ee05ac19a813303c2586c69e83fa8127052c4d3809285b3033457994808127052c16c8023012606744e58b170b8e3412011c14b0c3e18040118ac30b9a00842cd829d0a62021416b82df0c6651ec30d8e471e46374c66f84b909b623840c895a085bf008c0a580210c3e1734187859b053a2b0c042860b08ae0b7c62c85cb066a0ddc0a083e1107205ba19accd110ba33e216fc13f0a62218c06684570b8251d2011c14b07b258fc0a583350c660b7c16c819d0046156c3d083d907f2105c1b98b17139634144fe87e5027a22d43f088a9097614fc21c86d11496277c25795b904ad12eead6852e866b052c1ec963f06690f8672e8518866b0f841ec814b05b20fe420b8373033a2c5c19a813f00421484431961d019a170445a94751152115422b816f0a5e01ec29f8439284d0f860a582df87b258fc5c0414b82960b7c1f0956711610f8616f89f70a260f8415c83ed0296187c2bb85cc87c30b7c4fb82df1666052c28983e1051e0c3c29085910f6634d21f0c2df029600843898b330a2613d4187829d010a033c30f85cd1a6a17b41f084bb05621ca4aa742df82960b7c13e88b086eb0dd455242df82960b7c13e8e2885bf0b7c2a5827d07da144c15a814b0aef0084178891b123a226c4a78577051e17a43f6830e8aef166c14e8531010a0414067830e8a9709f40a58513056a0b7c69a85ed0c460a3c3d98d15024600840a585130a961fb41f0829d12e601ec4a885770856284a311cd350bda00842cd829d0a9634522cdc6cd0a7e2b5c21c8a4b094a01ac485924b1bf250522a5c08507c10b7e0a5861f04fa17320a5c0210a265b241ec82df0296370c170802d0a120e5c0ce83e9175a152c2cd8c6d0a62325462f85ed155d152e5d6863302b204fc0738bfb296e317a16fc3d90a260b7c6b4819d0776152c20b414b87b25b2428982e1005a06743118397029630741bb88e90c66166c5ce8c4b1bd617b471748e9872e164c0a0815901ce3e8406780cb172d052e1ec85132d920b840168623072e067415a814b0c66) (q (ReplayFast.packedGroup 6 0x66c1dc80590012135417d83990d9e38f202cc17d008a14d45ad80590026181c41d93b311461bf4adb84bf0f4e075e56185e6829f0f9ca1988a315ea15d202cc3e70c0e164c41d8b5b00b250cc32588a30f3618d431f87f31b3e04c44288a1f0b6e578c38c881880b32d6c18783991222427c17d905723924774046820700b243c433e847703ae43da02ec0450a6a164c5ad8193029e05243d0865113760c3c1cc8911213e0bec8e491dd011a081c878867d08ee43dc02e81d693770f9c41d943327da04c499e96b70f4d1e8602283e71076002c26a82fb0732192c9f6863f15b90bee4dd891081c3186c41d8401184657dc0a4817d0c0e0f9c3258045073203844b784d5044e24243d086470ac2179caab84be81c30f9c303883b046e0f1407082fa9223087410f84d512212e060be852e96fb06744584b75815a06744a742d985b2067430f42d9a67e18844be852f02fa0b6419a4b718a2e52425b4c0cb019a2172573c8b3116a24041a193711115241e1f98173120e08a472c4251936a235c1e8884515ce09425adc28f17112d661df929a95a70b4c8e94385870a4d123a8d61f0ea22b4c7904b53839e087a5a7c13f02822eda25bc639096d27ce32789f281af0ff406b441f88020f8c6e2841f11592d2e36685430d3a1a6c7168a5a968f1b6ca188742966720ec2474ae596662b925a0cb8916be216c5c64b3d963a2e2a599c42900965b2a598c7590e9a3cea552caa5154e33fa596c7ed1a012cae42b8d5296430b1415c8c8e963b2e244308b5e962f1aec62b4b15a0fa44940b28f209623346c5ae837b169d2c2e426895b01c235ea581ca45274a4e1a57cc81b07da1f1a579c3e319e12b7699e92d8942f20d431047158e2a285a56cd11f225212148984ad388fe3cb23a8c48b0ea12a465488d2e95a34384876859720a92b2609f8d20940319d45004a91952231aa561c55b0ac604c253cc5f914f12b062728698957f0e544174aaf947a3482553c8611aa52a964308d009547169c65e85e69507218464948999132555200bd3a9002d1ac608e86b0921f0dfc0918880829b18d40a646f187ea032c48794ca8ddf1bbc806907102ce3bca377c6ef2042058478a46ef82ca058c7744337866e41b2376c6ed15061bc43774a839b8235c253fc13f02822eea530c5410f11297e147852e85b3344c29782e7027a0fcc1bb9249116a24041a181d11152181c14781b72d9256b43078577101e02b452f807b049e145c16c4a5f8c0e0a3c0db86d105c227f6022822093d30ddc17387b3237923c643d83771071218e15e8904861f218c1c18381061d218e478837f11c205f4431838313f91d5e33586710f110c961928cb30eae1da48c5418b8c2a062a250c4a1008611420ebd04903ad004600889e88a6f004429b4a3b80222fb2116c011045928de0088c2c945b0044b244a2380223132509c01129f114ee008853a941700446054a0780222e924fec01116b127ee0088d5890cf004443349f78022316a4eec011193127660088cd893af004466a49c9802233324d4c01119dd25f60088cf292ef00446a24975802233924b9c0111b1d25c60088bce929f00445eb494580222ee24a1c0111a4d24fe0088d06923b004467e48f180223492474c011194523860088cc09193004460c48b180222e6244ec011186121fe0088c2090f7004467048658022343a431c0111709217e0088c6e90bb004463a48598022318a427c01117bd20e60088cb690370044694480f802235ba3fbc0111b611f1e0088c888ab30e3c41744bb80ca540a0a8c2cf02a20bdcb3783e30f6d0bde16781512cde0ff4a4581ed1006193c17b8e0c82e322a40b841ed8e1a5a220a8c9f9012a0f8c0f687c7155205420f6c4bb03da0e3c1f182cf13f20784118928300e201b4032962304ba151c0bc95e316421dac6a888f10fee058c2ac47f79e1a447a25dd64f091f12ec1fbc48f07ed1fb66a988571aa91f1e38681508f6f08c4b418c288f3b18543ce47a190062274155471f81f23bc237fc7670ec21d548a4914b229a1a6633393408c9f20f441f81ae8c8b17e44e446438762411a31dc06b08e50de60088db119e60de4662462d88da4dec34b882e8c47215c5e94621802236ca30fc01117ed183e0088c408c1b004438f460b945a1e7c407913722fd0f861f0893f1a55180e0088c211a4e341ca8a8c628bfb160404c80c28bdb275c2f69169090e45222f6c48b2ca917a677e90f301f23da22e3c0f31f8d14d629a85c3802221ea1a3c331068d17060088c128b2355a409d45778022353a2a5ce4d01ea03f476a453580222d6459882b3167914c61f187df1aae09b2297c011170d148630381b7802206da28ccb6916f22df45b8842d08ae4502289c2cf2c4513d640b917e897736ec699885b1b6d063e066818e891f215c4298d2e87ef34d44308db887c30b1415f8c4287b754b4a5f8d5e875b17cc45988b7136a21e457896212ca50c3630393ed27664ffc270830c836f22140db436b8a4602b437885ef103627644a083ad11ba301a19ac011198905f6008817c861f00445ac817d19450c3692a863c85bf216c5fe42db85ba2e8a16ac0112b4d0a8e15c83ed29de532a147c011036d09f69b196aa84ab36145bd85331a85093e0088d8083d347c419841e792f20a920eac15505d105ae06e958882a3) (ReplayFast.packedGroup 6 0x35541e78d490bfa34041bf96af07de464c42d89151aa22dac151845d18da0bdc3d88d3884cf35242bb8d470bfa34041338cb1121e170a133cd490b2a351c2ec8d550bfa34041e585f1278615442bb85fb07be0fac1778389033e2f5442d81730c265abc6a888b312a226d447784b104ce047480a832d24de1e7c42285710dce130c69c854109e1099e1f7813f2baa1f84133879f0de50fae2ec8d550aee170c66b837b02820fac1e596af083222d48c9885b056222a448a8d5116d605bc22e807b072a5ae22fec1a30aed17662bb819f27522f54658890f0bb116562bb85950bb3068c68045958b2a1fb22e1c19f17a916566a98d490aee067c5ea83ef070623e4b57811d232624545b5949d18564e4491c85298886354222ed49d18550bde42d83ef02e613041e58841106a18cc3098857027e523c45988bb12a22dac6a9845d0546354463682f71a86335c3f48a69148e351c2ca83a326ba32c222ec8571aa60f8c2f9837b06fe335c658944308ba351a276c5d51361100e30b8a14838711b4320863f038509f670b950e838711bc0098015149d053e0a788410e8a170c02c93912752228c9d993ed008a192c0cf93f303461bf43dc88250386308c0f2827d05ae1e5213ec5430ef614a20e1c3e7107609f20a7c8410e8a170c02c93912752053c9d993ed0c961dec3bb882f0d4658520a7c8410e8a170c02c85f9029e13b40e186cf14b20b5c3bf8629106218643e286fd10821d142e1805927224ea441d83e727da1ee413ec4030bb21e9c6d5823d04f91766b4d88d289db053c38784ed0efd170e36785c289db1adc361814f1106555c3dc83b5152d053e27688410e8a053c02c85c3a7661c2437e85c1881215622d6c9b929d116ae1c788308a430e3c0ac414fa7661dc438484ed2722053c9f687b913a64ea44fe414f87ce14849d9870f27224ea46d7814f25fe5b32290d3b30e1e4fb43e287b9169618f2276c6b70c95110e221885b1aa9110e29082c50e8a101455393a919620f1c1bf8419137a104e2a3856a84733e84834906f0a7641aa0fec85b198d071670a9342830312cc4a9400f84061704102835500e617f48ee81fd001e12b425785ab0b4a06042ec85e5078620fc32786710876110c4ca81c523b20554b4d91f6838b05244b587890e7506060e282050406003c25685c10b562d9c1028203001e12b42e0841306aa01cc0aa922123b207142d585fd03ee07f48ee8181003617ecb66942d076208e20c0c1812d3605fca1684e12ba5104e0cf81c586aa0814101800f095a17042d285ab095e01cc2fe91dd082610f427685ad029219444bc81c48b5b0d540fe807302aa48842e14413840a080c00784ad0b820d5403985fd03fa477420984ad0b4a16ac0c885ad0b872cdc2974239897e1b8411c45ad84f6060498f865088270d5403991db02aa48840d284132c860f1429782312d362cda007c203040a170c0074011889e5bc4226400fa3be0d5403985c103a2192400885ad001e15da324c19f0aed17f610185c1040a0d5403981d12b1a1a9435187510022186c2d885d50c3618a42bb43eb87d6335a008c13306e6055408b85b10c12185c4b889d7045a492445a890106860b9c008432599660c943b2875f2235170e8ef87508b834a4c1028203095a17042bb8355033e05622e0c20504061d422bac97f0cea06cc2c084b9089d098e13180d48a5758240d745218e8a0a3a213c02d00b11046038846286bb016442085cc867b2da450380cf109d0bee45882b5140d0b6632182a4832714ac4018e1e80b314bc31082d900b2064c30381b7103607c40be85c116b628b417d839912fa0b9c19e80a30f4e04741ae433d85e2246c44d837f01fe0cf41aeca9311cd0cf603d811d02c21e9c7ed830da1620cda17dca2d05e2245c1bf88a327664fb49f986e70f3e0bec46489d91aca25d217dd3ed0f3e4fcc51682f1122e23cc19e812312e507c60be83348327188416c852101c3206c15f860e80b318845ad956700b1027e12780cf0f8d016631082d900b22d6c3c693ed0f3e06940be877b013e192c45193f3143603840c982d7032b23c402e80cf144503861588ac505ae085457c85ed12ee247400889d70b820b9c0704193943620bc3508ad91c5a15da04fcb5b03b61dec0be80450f1a0c3c1cc809f05aa2004859913b225e196c0798f1703fe436c02d913d0c9242a423b8819224d027e0be8399061e027c3d3861b16b61dec9f6878d07ce181c0c9827b032a1b64186419590760654b59835d0ac213b20cac83b082217f20c9c3e71076064c1d384270b01064e56c8576813f4fb418c817d02f2186c1cc830f07ce181c062883b032a1f8404f95b5145e1354098409f8c36156c70a85e70b6a09d40c9809f0789065606281950f7e44e4ada91b125ae57943508e4325fe44d486c912508ee26720cad6292271017643280cf10b101660d28b5b00b226f4062883b0c0e05f402e85c301ea03c40768c230c960c3c16a880107323ddc8978f1709aa48c40f8814120ea0654b4595aa83e3272415f88c880bb05f44be83e7137a050402e82d50c1e0cd440d943327da0f241738a2d12e61e7c070c12311cd017602e830f10020e6487d405d808a0f9ca1986cf0c96228c9f68c2300ba4194410959a80bb294c0f892910f4d01665ad80c501c2186c0be804500ba)))) (q (q (ReplayFast.packedGroup 6 0x185c66f47eb89da16e227ec4fd0a6d0d0602f83410fd5226628b85151711220e004845090a321846854815810a147408247e78fce36da408d0930ea64202405d06d224a165c89c47ed8a3a2e223edcda71612348237cc6f922c91f5e1018205028d1f3e19b8f61095d1e9607780f91d9d1e866b98dbb0dea31223cdc831105e1dec3c347978b9257d457e86db0ef652f23cad08720f21224778478f879210623c6c53d249506ce39b873910061eec45540d981b206cc2f5477b8f221f3a0d9c69b03651be637c91888c57010c0e6844c8aeb45948b78479229d07362fa81cc88ef185c2ba938687270e4c8a0443588ee10d2230c47708c1117e23b845e891b11dc3154267891a099a041c08304cd122624482668a4f149c133451d8a3a099a28dc51b04cd144628882668a6714cc1334487890e099a242c48504cd01fe03f82668907120c13344818902099a23fc47f04cd11f623e826688f711ec133447988f2099a22dc45b04cd116622c82668917122c13346ab8d56099a3b8c61515790a761e3829c8bd31aec2f4464b8c96457a2fec8090bf915568f885548edb0b5c3c742638d0a098a0c9c2d303251d7e1e189548de30ad4378402387f2008a362c53f0d891d4630b8b028e770e543d245ff8ee62b022e2c5ff0b891a663b6869883db0b740f64571ad7e28aa165c5710595128633584a087e329e45c0418787e2061a27dc3fd09f5106e1ff841a8e670f1c473473187c61f5a397c0091469133e16b84ce8dfb193c3cb46f39ae6215c6ba46d78dc21b5c649885719291b866c488571b151b5e36b81c918021b6642b8c028daf312442b8c4a8d873ebcb6384ae8d6f19ac4ea45758bea185c4ed855b2d961a842c591f3001215d2352c547095d16862d091288947256c25188488d4726f49e886328cf31fbc6f1464ba10e165c8bf46498606331a31ec23107ae0fe41e245e983ca1afc349831f091d17662fb82712df613da2e3c63d1711170e2e185c70e923ffc79b80eb1f15171e79c900101d63e322e1cb310e9a1d6480180eb1f1d152e1c7965683eb12ac0a3853d1ec102160428266835b2ba4133404d8cf201348ef81f5092214bc944862900ef1a9403b81ac861b152c72685c71df907d618685c30146477c24881f70d4a1b5c0fa91290bd2176477e45e981fa43d2186d1df09221a9436b81f509360c342e1d1df092207dc35286d703ea01dc59b81ef239a17a42d085c301f603f435286d71d9517a69a688c683df07bc2f445958b2a57aa0f7c1ef2c5d165632480fd01ee3dfa186c1f70d4a1b5c0bc8595061917668ef849103ee1a9436b81f50a963b1c0bc90b10bb11926b2d8e368c7b2dec3978b448c472f8c4c98b24866f17642ca83368bfb2a0c63545ed870605ba2ecca41066d17163df94dc8b873c0c0b2905c8b435b8479144af8bda12bc133459f90c22b245e4459582c605947734577a40a280422745718bf22e022aad293263a0a9222bc45704cd154e0a78620884f1d14213452985ae1ae2254c9a906ee23821aec3bf05f2205214dcb8d1716215c5af41ef81fa03dc7b841998e8a0d720a3c4ad0ea2099a06ec75708a1035e06b82d70331035e16b870907ce21043a2805907fe20ec29780dd01ae28cc0f083c5147208dc59b84d5028d03761f388410e8a01641ff819101ba0a6c0f78ab283332e0402280570c1d037606b80dd01be21043a2805907fe053c5c0883b0c0e228c02287a7127a066413a85e70226009426a93ed24aa1f6c484822081af21043a2805907fe066c2e983e703c2243406b445d8b0e4fb2221c4a92d7a099a216d6a504cd103e216826687db16842e2859e85ef027420742f38c0a0ab4a0593f0829b05345a6880685db04fc4e342678bfa099c68042d1a4aa4c0a133c2d10e8a15dc20282670c2e2a9442d8d5514a24ea4658854728fa0bdc61542d185a235441f688a30fd90b46179857708ba0fb46a9857705e62dac1c1819f1796188c1688ba1057215dc9c893b3172a1b9c1e4822b015a0bb409d42f396d60fb46a9838305a231b469c8b2b1aaa14a461583c9015a04ec48d88d905e64eca1f6c2d10aee099c6368d5116d6185c1f682b9029e527c9e18d551a7217cc221850f1a8627b406784b318560f8c0cf80e717aa05ccaaa861512a6464c45d85d1120a26343998731122a01f405180a705e20b7465894e51a722a842bb8d4715be15542a9842f1f91110e2bb8ab904cd0b462ca8d3908860fbc16885710a1e2dac6a182bf015a55ba2b8c5711aaa099c2bb85951a720d3c6a385ef08860b445b580ad27661b9c44c8d428b2b15c46aa8595114635422cac2d10ae235542bb8aa727520bdc65845718ae2216c6a8457184ce15dc30b844305a2527c6a18d390be61bd45b580ad1131110e2e1857685a319245ea8b6b18560b446a8885b088651f46aa42d19a8615dc1338617080a30ac9c88b2d293e34e45b580cd2aaa18542598517116e21e4b2985070e5211547f082d08a5315dca3e93910a5113d63898a60898715043898e1c88bb067c5e843eb87d6202c27a43eba2fa20448c443a38746202c40b903e874740f44089040871320ac6e4882e85ef067c5ea8b6b1332350a133c5771a92165413382f71962510c0cf8b6b19ae068c5ea83f3299a34048c9837b122a0e8c22e42f78aee170c2ca826727e6) (q (ReplayFast.packedGroup 6 0x54b41bf87c71282172c48f8a2d0819037e02281a504424acc06b409585c2272c170818d0a8614bc04a819d01ce0cf47e640958a860b8429f86d107f206741ec85090c3e14bc5c08d13045a1d1402c8841066a093c066809529cd0006368818d0a8614fc3a282dd00020f5c06f83f9151e0ea450e815100b20c7c0ce876f0e6e16ec4ca8aa92ba61f548eb873102f218f410787f70b0a394cb3c87991e0e3c240b083a281bf00040ce800105ba272c0008543031a14fc29789b1151e0b7419e86d101ce3f3c202874501be2024246898b1382219a06fc74500b20cf430f87c71a2654ec19a824f012b203c48283ac80031b441f18001012a079c6e2809f846210044bc948b2cd60b6c4568cbe812b00041f185430e8a037c02c884105ba1b440d280e527ae027c0328b81004a1f7c04a826d0056083c2e6882f032e1a9a04fc5431036150c3a280df00b20f2c509800127ae03941f1884105ba1b440c6852f0a7e17344be809f29fa08843068335036a0b9c0ca8375141a028c48b87b311e625cc184860109d1027e16e86d100de51fc01287df012a09b4003c1f7105d00061f185430e8a037c02c82dd0da20634297853f1702000402e8007013e05d411081d10ae2206c1e5840d032a1f1c12789150146033c46f955a82eb037c1f180010a860634368853f0a5e001c3a2805917020e64404809f05ba06942b881bf036a017428781c11b2212344c48925045e1b9c40d83cb081a0cd44be880f0f8e093c48b8a0d0be6033c49c87b31da605d49ca422f8a5e1e04394864304e608a4119896f137a203c3e38431049d07062b8805d0a5e028c40d81958796103440787c7049e34ec48d409f8a860b74118809f125a0a920a4d6910919027e2a1892d017d001e2978b8100ba0b741128227000e1f44a3987810e6e1cc202ec60d13920ddc47440078a5e001c4e4805d11d20ddc7e340078c1a027c7e340018a861d1406f8059108217343a285430a5e063436882dd01be01645c0849f09320004044808b07c62104404926d105e20c400381c103f21a2c2b480c9034a05243c094731eda08bc2468989124a0bec7e4819521dd0bee32c8035086908be87b81951f9d05263bd92c11afa052454440c994721f52003c2dd2b36308c56340018112022c11f8203041e0e6485285311012069c084800121aa3f3c884910100b6518401d88bd000e1cfc06493648003196c2468989130e480c39f926128c2497c7e490fd219e0004341845f019e4d9206fc3e30a7e150c0f380df05f608bc41b82ff1702053c444888485ff079c17d853f01be08bc2a182ff071e173217fc1e705f61dbc16e86d1031a150c1ff85cd046a20bc204954906be05e451342fb85ba1b442a187810e021c3438882fe81bf0b74b37823102a227e43b7839f01be10920f3c543034906362a182b1031a079c368878105f61c043868711160a0bfe2e085cc85f71b440f3818d0a7e150c17d82ff03490bee1588781033a14d40f091450b9617345c080d72566239a11ac273046a0e3c204841a83cf150c29781e71372150c0f3852f0da20afc0c682b10f02183c1188fb90c3e1004a45841e856b157c2c641e78a861d1402c818d0a5e14fc287835d056a079c43d89d909660bec4fb831f2d3a232217dc54303ce21ec1ae819d128a185429780cd1702277429f89d9056a1d1402c82b12a761b441d641e78a862e0419a82b506ba06742a1874500b220d40c6853f0a5e0ac428783cf05ce0ddc0f383e905f60fe420b894f16fa12cc5ba936a882f05cc09e948107e62b9a17dc83505f652040c388b310be2f3450543e986ba150c1bb82e70e8a01641e78543033a063418f874500b220d43e381870c3d0c7e1ec83f9063e02fcacb41e78a7e150c1bb82e70e8a01641e782b506ba06745c08835031a0ac44fd884f03ce21742f983f9120e26cc57892790dce2c4c44e42b5856a150c5c08334856b150c3a280590f561e7c1ae8a430fed079e41a887b107223c417383cf030d06360f387730a7e150c4dd818d0c3e0bfc15a87f685ff0ac44e542b59702271c297418d8a1e150c29f852f1376274c19e81e70ee61dbc15882ff072e0f6420b861f07d21ca42978d13031a22dc43c869f0c1e0ad442f965310b91a7e1cb87290a5e0ac432180a302f2275c03d82250d3e4774039833693a726ec0f387730a8614fc4d383f905620f644e9841693af344c080824f101e598444a49d38fee0e2c5c0852f0c3e271e19a82b1101e1d1402c87ab1a2608b412780cd075a539a4ddc19d03cd0d762a1881a83cf150c0f3852f1372206a0f3c543034a150c297876f0562079c6c680e083cf14bc2008737056203844ca823107c60f146148aa90e620d740f349b985721f1a4d8c543170126a608b95b8933b0ff411895cc9327185cb614977810a115c790497592e203d430ec61d22e125c67fe8fa70b2e3faa4b5ce1710464c740a3495582f20cda4a9d0ad0ee60aa249ed26b264124762078f1a85b328e411882d892233fbc7f5847f1fed243e7f18feb08f63fda486cf8512133de423d8f7c920b1fdc19a87ab0c41239ea39822091a7081447340998132234a473c21114e1134e26983f0828b15440a248e18f321ff246cd17f08f6454217bc5f50ab64e1c17b85e68fcf1f9c67a48d389b612fa458c32315e9118697784609157) (ReplayFast.packedGroup 6 0x206c52f80b5012a00b405ec0e101c900b620083e3291600b40bc8127045e02f40f6825b0a5500b6300855b0c361d7c16b858b005a2894903802b04d24fa4a6840bd8d9e0c649e38826800b03dc05e822103c6001207bc55b00564a9466f88a52db502f611382211042240a016c6010ab6186c1f182dd0ebe060c1378dcb13464ae2011c1a303ce008c0ce802d02b203dc05e81790a7d03de011819d005a05640b281a3010a1c4407e910b01ee3d4a0b2c1a3004601ec0ce813302ca28ec1c581e712aa37c487a402d87b2068c0164153861a07bc69e9282817b068c388808480df01c48fc4023834605f40f380850de60a3c03d8427033a0e2c011806f017a4d2c10e822500924f7205ec38b03ce021403d87132bd6054c07b80bd221e20140f09630817b16540008a370e463e1a037c07b051e1bcc04281a303ce05f40118427033a054407340238716067403780c101ce0cbc011406f8c0a0f640ce838b09f229ec0c1890b017a01bc9f08d3c89f30e2c3988049254a4f74a7b8d3d09f11cc61c5934b04391bce0d1808514be0b8400086f2851f068c0f3828f0e1d1c4e04281e70a7e1c460008a5e8e1f01ec04a86f3118e14fc0bc8e3701fb03e407e8f6c8a7f01ec6ec80fd2bc50a3e0d18a5f033a0a3c91081a302fa01ec1ec853f010a1b443028147095e01c421c92190f790a3e0d181e70de60a3c29fc53f01090a3e0d1828e8de701ec24d4549ad36055204ac0950a91109e1ec88410346109c52f467fa0b61d9482f4621859e533a303c085292117362b185b88b971bcc6854591a29e459423d917c82db15640b686d48ab316ec8dc4553a3e610b229ac6132341133e36782d70a820f4654e879a85f721845c4428587e652220e0c1611ea9061e0d182e113962e0404a96c9142e344c29782e102e61d1402c822d038222cc0c38d6904520cd4195897c830f14bc689822d038222cc0c3860e8383539c924887a830f1d1402c83d1045a2e0404a96c9142e05cc0c3888b066a0b9c4be418787b223cc5c080952d9208ac0c381c12c7e1f1a0e0c335038224141204187800214bc042822d1a26143ca4880cd049d032e065813d05ce061c1428c86830f0b9c1bb8186804300845f140d18c26034425982fa862b215c5a1430f8d5e2b3a172cfa70cd23b6a159c7730eee455211ac24b1d85035e16788d281570674055402d805a297a055c52f01560b94147830f10360acc30780e1046a0c54373870f101e02b42c887c7099e035c16b92b3032205e4af14315a76608d2159c0ab0a5e0a3cab385cc846b1734055c19d0156206c18a82350c1e0acc3e3423594be053c310852f02fa0cd440d8235062a2be405582f1122e235c30787c715f6203a18ac5cb14bd08d652f85cb14be1b3c11a428ba5ea19fa11aca5f0156183c2978af910362e042a9949d1236226c48a88df0a6a0b943e3822b0b3608d404288cf062a0414145850f2b010c56067824e846b1b3c2ac40ab8a5e297c055871307c6030416e81ed046902ae40d82e5062a297c04a80ab071e0b744dc80df21e6154e1bf833485cb297c0ce80b4836f216c67c40b597020cd405a881a81af02ac06b40b592e602d42a981230a5e1734451860707ce06dc42693b30f3e1b9c172829d128214bc307880f0bde02b4a6f824e85cb038429740b592e621040d285cd02461ecc398852f0b960e3c57c89b90e220a7417289591ad602d44de473192fa1d1402c881b0e6228b44b982e7079e210429785f10f66173416b86cf024627a439986e701c21e243d880948e6325f4516852f05ce1c464dc89730f66048c399470185ce1cca364c57f25791b1e26b804b0b06591a353d14b22f211ec8b0469f8a66149c6b8468f87624de2334c34924b90086010885718c1199e8a7916508fa3cca27cd28323f213e21a0c68f0681190e3b08b888c7b1d54a79460da2863c8c23e91568b771b1c52f81a30b7517061268ec4832f065c88345bb8cce19a436386cb0b0b297c493848e8ae3168c9bd45458a3a0952274c82f0b5e0cda254c48b0861117e4ea85830c6a10d6180801323e510c68198161210d107e218841f090e12147894431a23a3c3c244912a883f3c2c245912088373cc48b6848b090e12048bd914d25ba458a20bc3830f1d0fe61e3841887b70f6c79743e9a0fa41fc2408ef087b712048b041fd879610641bf81fc85bf0b7c60143ad8c6a1b2452643a998020e964308bc8874710b4902835da2f245842418f2e868b3cbc19ed14b091245e218fcf2f229611f48b04309890e452a182c7e71b450c0631b8445097d0bfe2fd8b8085f7115c28342db810a05ba139c00129f508be32393632a91079e170828e83830e0425441bf89ae160a0cbcf0308fa43fa0cad11321fe11ec883418d87624bda0bac703124d057649f851710c9037e4078517049d02562a280018a8614fc000809502ba1b442e6852f1702206c18793b30dce037c3e3860f0b2202b440740df8e8a210402c81e105ae4ecc06f8a3882bb150c5c0814f0a8614fc2978001012a1b440c6850f02ba21fc49f88650c0623a44a183db015a54b425982d7036a4dac49b89410f3e0c1418088fd113e2374129810713c6031403d8229074a209c11090510fc207441a289c882bb14fc2a1852f00020634072cfb90aa6053c0ae860f0c3e203c127833513da))) (q (ReplayFast.packedGroup 6 0x84c07e86250f0e1c7466d8647263a201c9998a05101503f6002950500ca038c6d5933923f21e342fd85830bce15fc07e84a50a86336c999811f940a052a07ec065137a24bc8e687cb0cfa336c416860b0e8a28145de906f20ce3d44359906a8193001400b80ab0bf6185c064803f158616cc497862881930b3c00283e32d9a067c2fd95052472185c00b80ab04620aa415292e907720ef428685e70ac2001403580890192083c3f595d31472151a064c00505521fac2a3942f165e0322055c00507c608c40cf8159135256e41678617021e4884b6682a9054a0ef49f44031800a005c1f1819f0bf620ec53a80310156056c30b82cf01fa26a4adc80670bce043cb66928325d20aa207ec00514ea056c07e881902b903f600284d50112047cb6c849508ca03f208fc0050c2e20ec2fd811e82bb2dbc2dc415b800a02541cc8a052722067c4de8159100204b416780ff9002056407f907521f604941628a7e81ff0564557830503560b1482b40ab800a02ac00b809500620e645028a7507c620ec0cf85fb0296185c07f83e51b8a0b3c10e815102b629142ad86951251056e002861707c64a44b66826914ae58a45b64151800a185c2e68337270e04c20a5c9bd02b2200440540ff800a185c41d85fb01ca286c52296d91546004c8f140ab800a005c04a803107324e4405592dd017102ae00b809500620e640558697017102ae00280ab002e02540188a75033e03fc6e282cf092e0e6450280fd137a05644008b63061a04b6219888720e903f6002883b0bf6185c23380fd023f326c6cf8dac81ff005c04a8031073202e207ec0050c2e20ec2fd87170ab61714a0685e7035e12f413a40b9859e0892055c005002e02540188399140a29d49c880fd01fe02e405540ff800a03f41cc8a0527221a5c05540fd800a0f8c50d812d0aed00c601880ff103203f207fc0050c8a1a749f9819f08d237141d0862081fb0014018864514ea4fcc50d93910d2e1a92018c0050c8a18fc53a93f3143617ec59f93992722005c04a819f0062039441286951bce032c2098158819716dc58a89bd0e1611f41c94031800a067c065864500621882065c4d527e601941d04031800a17ec0cf83e3012a005c53a93f31436135401886450d7e18fc33e8809272220ec11f87b5105e151c10780891b5a032c30b8d9e819726f40ac864b1b7e196cace8989240651841c94031800a191435f82cf273215ac71689bd02b24ce40ca862112221ed43258ad1072600c430e4017800a08c40cf83fd019629d407e93f30c8a286c00b84d5278a0abc349869d01c9005e00280fd0196191453a93f314364ecc1cf83fd07c608c400b8dad2d9a099415391f1133a1a4c07240fd800a032c1cf83fd046215b41f18a0f0bf659bc6e289f9059e0f7407e8b0b000a0e7c6e289f92cde29d464b82cf07c64e4441d823107fa283c05a855519a60db40a5811f07c603fa0a5c2110d26052a07fc00500ca20ec07f8625272e1604072411f800a4e441f18d570a621e9c108820f01fe151c0fa939681ff001422184ad0aed03f600283e300da4c1c2128dad13a21d4207bc2df17910396255842c81bf0a9c20882a48197032c06f823107fa0f8c5078151059e24840608c290e0e38142048c8481c347d4239842c81bf0e3c06540cf800a17ec26c84c6819702540a887b1091d02f65878004816b001430b82f68157151c20f40958346001202ec5bb0da901663f896748047115c83e40058a5e02ac02e861f045a093c066817314be1d1402c8841106a02d404a817d000a0de44be89050c1e0cd4a4083cd116622dc01188f30656226cb398241048603fa05ac005134e00140ce861f01561f1c1fa8a5f0e8a016441a8173012a05f44be8d130c1e0cd446a953a812b0254055ca5f0616001204fc0010d0d025652f809f000a0b841eb8509077635a4b1f86cf072e02549fc8aba813f001402e802314be0b840558095013e164c51d815905aa200484290651dea03d407d8fad2a0a3d62055ca5f0e8a0164002817d00ba0cd41e78379106a0b8491c8ad50f6235a408e81b50f8e08a44be880d02e6187a04fc97d14be1d1402c800502fa017419a83cf00460de441a823f080a1fdc3d5861f049e037c40781731a260334a4089cf0196573c2f984b30fca22ec091811f058e17443f1828280bb0674002c1a514be00140558198805b2b844174005834a07c40be8a5f0e8a02ac02c897d049e297c3678333033a017405a814f005a225448a8937019e025407080e501ee02f44dc812d07c6064c04f8787080200141188641107a0a9470686330aaa02fc0ad8141047103de0ce881a81cb297c0a7819d01c2025436780b506ea057449f90f32a5a21fc09683e301ca21642008231017e027c15240e586661c3ca7140e194be0ac416b82dd06ea180a067c02d122a0f3c0ce833300ba297c40d8a2d081a03843d889b8805b0b9c52f819d016a0ccc4cb88fd103600b43e382b9019e0dd448d889b01ca166c40a40e594be037c05e810505ba1c3a016c333033a206c516805d14be053c20082d7000a18cc30881410686074401680df101e12cc05e82310e6a2aaa05ec81b017a297a016ca5f029e18cc05a859b0f62021422b83d301c241645568efe800b297c16b819d016a1804367861b0ab600b42cd87b102d6391c002402d833a) (q (ReplayFast.packedGroup 6 0xb3c1f182311bee30a433981fb03f21b7438e84dd019e12ba057c005000e005c0f280310c8a078c1678dc507c608c43f780af019602e406f8c290ce6381454040df800a371400b81e3000e00c40f28645015e032c05c84b10fc20b3c0f0809507c608c40cf80a3018202d42878a6509c2574c0fd81f728be0ee428691d90b5e57ac4b280e5085603dc3aa8d7119ea331c4a587e511fe16f426640cb83ca078c16783e30056193c6fb89951c6219c434483c10a1a16bc07240b9800a185c1f185fb0bce50b45618d572d9902be002861703ca078c1678dc507c608c40cf85fb03f237dcae985310ac6478427096c128bd001e002801703ca00c432281e3059e07846e283e3033e17ec05786170172001c101820703f220b4ae985310cde158c3278bd88173001430b85fb247238c48ec8ac304ae179a003c031015e02d42a38005002e078c2fd86d30172001c6ab80cb024e5032003c3e3000e37da065c0050da6039430b801703ca19140f181e107c6067c2fd8d570ac616d48ec882709d207dcae984e105a102e60028617002e07841f1819f092229140ad84b4816b2ae400240af800a02d4057819f002e07840ac803103ca078c167809507c608c407f88c501be193c05c80cf296502e619b80b926661b4c06540ff816a00c400b81e503c2081c99940df800a067c0f0815903c60b3c1f1823101be03046fb929303f6051a06fc337017212bc8e180cb935a032a05cc25d1ec2280a05ac005015e005c01881e50c8a0f8c2fd820303ee08146fb95d3018202d43eb84af00ee4c4c0ad40b5816a53b494980e4816b001406085fb0c4a4c4a057c005002e078401881e50c8a078c6e283e3046217842f18119078a0a7c050855f0aca02bc0fb82052ba64c0c41340af800a17842ed85fb071100c6002801703ca078c16781e11b8a02541f18231033e28141cc80b5015e17842f183c5053e02842b181170aca201c01840af800a067c04a82cf002e07840f281e307c617ec05792d7109a123a057c005073228141f185fb015e05648ec86172d9a123c41d8524815f02bc00240b5800a005c0f08095073228140f281e3059e0f8c118819f07720f0408c835b016a47ec9e38a6f13b64a4c0a540b5800a0b3c1f1819f2d9a355c17c87ff015f00c430b85b4806326f407f812c802f005c04a80af073202ac05c80b50da200c424740b5802e025405783990156281401880b501720b3c1f185e90cda05ac3bb8164816b001400b8095015e0e6405580b9059e00c40cf85fb066e056430b85e90c5219b43b988c7055102be00280b50c2e02bc055801707c617ec3148149118e0b3c0028017033e0f8c01880ab015e02d42fd86170c52052460a80df04620aa415283bd02a248e405c8513285d05461f18179158630a406787b68293001430b82310cf20cdc0bc8149059e09b43398c29055201244e88150829337dc19b8049017242b40a840df800a0b4c2a180df118e4f1419b819302a1037e002854305a600741188a39055209bca178676816b00140cf8017012a02bc0558031137a06ac0ac8ef10172144c3678085168102be0028809015600c400b809507c6067c13c82cf015e5b3491c80b501be0884134815d0a8606644de815901ee04fcaf18ef1211210c482a876102910666002802b07c617ec31296cd03325bec2489199104229120ccc005033e03940d184670552383c6ab415d800a0b3c1108269005638ec31283e304620974072854707a61f544cf856127d1037e36986cf0a8d02d60029239059e067c2fd80b5095e470c36786290c2e2d040ae81590a7e3c8a05ac00524720f8cb6682cf0462067c12e815b0da612b411082692bc20d3c4de815901be3764af183b9016a4e346ab8071093502d64438b890ec61da484840af859e0f8c118819902f209b41088005015612bc0a382cf04620f8c04a819f02f209b40158dc5002e02bc68c9221026229cc05a87cb104d02be00284af028e0b3c1f18c29046209b42fd8809033e08fc13c8b37055251c43a284c304ba4bc4314834f264626f44438ef1033a417c7d48f570592024401480af11d50676246898713161cfc47693190592413a0ccc00503321b4c2a1853d0339068e25d9282833b001405582cf044200ac71d8dc500620f8c0cf85fb02f2189461487b719b61c7415486dd2442179c0988ac30afa4c740724199802e0b3c6e280ab07c608c40bc826d185200ac446821101ca064c2a380cf15860f4a0c9c0050c4a05e416c83d3118e2b340becac30b6905ae0bc81ef053505960bc8c2882bb1a7c5a0415ba9da4bc4ae940fda0f242342b79008819311ec83e40ab859e001404a80c9002e0f8c0cf80fd0156574c107821302b6036603584628157001407e80c9002e02ac018809507c608c40cf823f0db605746fb80c102f2541434c82a5077230fc51c870d1846200c276811b1aae000c044846d000a26f4276862b02ca1e4406c8575122206540b584d122ae5be4871416b81ea2dcc28c851111b505964b881eb0c9618744ba853b110e41f20aec00501fa02540648017033e083c109815d1f5e056a0aec0050426083c07e80950192005c0cf808908c6056e08f882f24da55f207ec0051b8a025406489bd002e02ac01883e30462067c15482a700ca4ce4a8280e323f20ef4b66826d0ce630a46d5878d041e) (ReplayFast.packedGroup 6 0x5f433c84b90d9606ba02ac07f02c2034c8ef817722a6437c34b91fd06623f9402a8309228d015602a85470e8a1df4159910301e250a431e823f081656dc8918f7b0422091c85d417795d605f422f8011001600248f986e90c6a112c2c0822882c33ac4743866b02ed034e03f8f1d1e6e19ac34b80d328d6113a069c1170cd6375cb6391fd02fa0024228826f09ae052a03fc07f1e5d020e2d480830d424dec22f91f300120042041c11709ae15c203fc33d010a01fc041848b22d6034c0be8ea923be43a4143845f002240d4005800902c21ba40a4920d2111117e22f886e850f05f42c9848b22d63aa4042811709ae054c2f385a3171216948c286ab21120d040b0878b206a3ecc8c140d3935e43a43428ef915d6299c9aa908909ce3fe48c08f87050e0244069447f88de11b431a8882867b1aa419e44138dc2345213fc27f11b2459a13fc41322fe010c8b3808d267211fc03380691ffa45c42db908f21da50d48c28489042a083c88c90cb0eba4c8413f88cb09be480c7c481c7006e05e481d448988fe45c489c8163207605247d988292312205c8c286a32766210c22b8d86890f0e5c41741df9f66209a0e5d07f08fe421a086d61b28c60432094c15902520e62086d61b021a0db209bc3d92022051a09ad1e119d9034e0698135026e072a069c1a910e221b4468889103be04f406944859076179a23bc1972396578a239c75522f511a6241846921790ebe7658ef7075e3cb2234c3af1ef9119e41d858110910e8e3b08755063e47841d1444d8eaa0e8a221c50318ed0e8e8b183a3229910ce08c895a885b1d5c227442990b6362a212c4af15d6051a18ac3151671107e8898f030906441a209cf3522fe120c8b34403938a0b8c0ca439f873e4492070c0e122250fd683e907908f6421a1f2cf7d08fe3e121eec08516690a86046806705410f661eb80cb15d50f5e915844b0d5e113431a946b028d0f3e28e851116e50f0608f814a877705f40b58e468773115c8ab43a18c1a0e8478d84791e410e8e23e8f3083731a540dc820d219506e634a82191e6a1a4c8b383a308fa45449278f890d76151c8c384c109ca461432f81b9049a230447d87490df50e8e34a83a322ce120410c8f3487471a548b843a18c1a1204243914085770b1415d8b1a873f44c423d911e87135b8c0dd4379950e2e221b0c1af10061b92197c81d0cba0cba195c32b1ae10d6e2eb814a86570cac6ba434fa05e40a423d9032868f05f40a5434391d623b4901898b068e071c01b902b068640921a3d0b9216a0d0e34186ac866b41f40b1902e865f1d64131432b90b6342a18cc7f313d62c3433d430b8a4635c2182c51b0fd90be617c8b731ae2148c68142f985f22e2428a8b5485f314b428b8d1085b305f416c42f78ab6520a16cc11702950b567a48ff301f23b72168c7610d4d0b3e1679143228211fc8a442cf859e455c23d9168859f11e4242915e800b133c00242c792be001215ad6d900090a863f58004853f1e5c002428f8b7200120bac17500090a0e3c68004839b073400242758c560012137c8ab000909b64c9800480ef01dc00241f583ea0012134c477000909962ec8004803b0074002425b8bd60012127d3970009090e54f8004848313d4002423989860012117c4ed000900460088004845b1d44002422995ca0012113c403000907e649d800483ef15ac00241f194a200120f7c645000907b64ed800483cf253400241d1948a00120dac42900090696b65800483475b5c00241a1adf600120cfd6cd00090676a4f800483334f640024193a51200120bec617000905ae2fa800482cb1864002415d833e00120adc1a10009054e2a0800482a314f4002414b8c5200120a4c627000904b63128004823f17ec00241198bf2001208bc5f7000903fe30a8d7e81c343fc2448f0281bf4c7494982a881970d3c00240bf8d2e0d1a05cc6f70009013641d829a806320fc41d9538802f0014a4f854106c1001e002801703c607840cf8007006202e41f180af2bca02fc8ec856103ca4b5c1678dc50b72032c2988131009a10a2065c005002e0784003803101720f8c05795e5107a191c30b87b10bf6367a05fc005107a191c30b87b107c617ecb668d9f1aad02be36789a30fde02ba05cc0050062185c00387b1002e078c0f08dc507c6067c05c96cd1aae158c2d880bf000a079416788ad132a4fa48ef854329a102fe00283e32d9a355c30b85fb0c8e20f46cf40b9800a185c8ec817c80630014003801703ca0b3c0f0809507c6067c01880b9195e07ec0fb81f902b226f49998a05025a047c0a98001135d02e60028017000e067c0f081590f6207940f182cf012a0f8c1188d570172255405f8399040a0a842e4825d01c102e60f0815903ca07e4ae988ad0aca0be40bc811a815f2aa43ea4031800a1ec40f281e3059e07846e283e30462200440386cf107a1e6494983c50542267c2e486e7011a0e8a003c005002e07940f083e30bf6001c05780b9100e021c32380310dfa37dc03b862503f607e40a34031800a005c0f281e1015e001c4038647010e00c432283e30182032c0fc899a819700140f18d57033e07840ac81e507c617ec4aa81f7040a2084ae980e129da049c15a40b9800a067c00b81e1015e056400381e503c602e46ab81791eb902e600285e50bc2005c0f280310c8a))))) (q (q (q (ReplayFast.packedGroup 6 0x26d404f86e7003a1f8452d879f108a17cc2f88b7313be2dfa00ec7e506762d24a4a8b7e801f000405a800f006e007404380a505ae06740b285dd0d9a000400e8ae1087a10e408b8279013e0f4412084ef072a538404780fb832603ec7bf80f51e8903ee07680fb1fdd023e13986cd00022b84404874524421f2c821896b2432465c047810b1ece06649b2873f130e12347c280fb22d106667be80fb22ad042e8528f6d203200cc883905d0216434a0c9d10b1eda03bc7e640a58d9a000401b800f003a2b84043822f014a064c35c950f292a114a0c9c0a50d9a000401b800f003a2b84043822f029e0b4c0cc93330fb2193c403950f287e064c229877f0b1a0a5c148831083331ce43a040a5806e003c00e808705ae1b34000814f013e2a740038724803b1b340008a5b105e00740cc950f014a5acc4f887ba814b053c3198001014a13bc16b82730382104430e81eb01f6089e7c482cd1ef9070659b849512ea07aa0ccc0010a5100763668001095e53a410a86b8801f00dc3668001118e003c0ac8165033a07e400e8a5b184616b200ec08703322b82007c8c70d9a00041a3800f08ea3884252819305ae1d5a007c001068e08bc366882f14b602e423281c1095e0074007866f014b0b5c04f401d890e487a007c001001e032c00e814f080202943ee82d70116191c04f82a50ca208cc39241c18002296c36680cb003a19d447a96b304f60b5c59b40a5961a0c7418992d4806f1b340a7800104c609f452d82d50cea0f6c0a380a5006e066400e80cb157e1f7416e8837287e1dfa01bc00105aa09f452d86750176089c01b40bb81ce4f5c05d419994a6056405dc19302ca052a01bc14f0d9a0004131827d05aa0f6c0a380a514b619d401b950f0882190455f87dc814b1b340008c5504e500de000827d14b60b5433a8193029605940a786330d9a098c1ed8209072a029401b90c50f4a02ec56b87dd106e1dfca768f62814b3cb48b480f31fed00de0a786330d9a0004131827d05aa0f6c0a38a5b0cea20243a2865b091a262405d8ad70fba190441b91cd0efe013c57a94ed000257140409203034e00dc0e0813924be029443640bb9ec2376404081990a2e02ea040cef101e63e9a01bc081006e3b9a1edca5b0cea0004117814f092a010c05c81930c66052c0b2815901ce25d410a81ea85ab098c3668001094a0b5434e8ac504e50b56366800104c62b1455d427d84fa000405a427d8d9a00040438ae105aa05940ce81f911ea09f422942d5a58209cc00086cd0efe2b84043814f04c620840ac80e717f608540a38e17100e47343238013002a013c96282d507b62b5c1ca8209243237641ee87a51e790f763318ffb1db63d1492c8ff687b70b7439242638d9a053c40480010e8a20bc936811f068e052c999808725822f840b28e170d420f443bf815901ce082c00182dd286213045fd8fef07b63f6c1ee8fed1f82196c13143dd80c2140429b8ff687b73e8c7d58fa91bea3e720e0cf4d03823b2a184c3ef180106c632381b1250a0ecc4e1427184e20c221e7cbc505722ea21e0c2870b9d0d9e367814685ef0d9c5ff42b585ee0ad499d80e486cf215c60043458a2e0a6a1a0cccf01de03e476f421daace295418f8849039e1de410e433d90021a6c3fe879906cd008601082d4863f134c163430786163614183830b91320c2c5b9430796f614b46ae42f9860e22646c28307113214b45bc885b012a0be2183cd7116e6148c6ae42b3833a0594367800501ce2fec48842878aba1e4412d405f8d021ab4935805e833705940cd426f8432081c28f82a8848f29fc675813d17dd08a60ad87da833304fc5f3416782ba05620b0c3cf1aba149c5bd415b827e03da078c2e3138a0382075c0850535034e14d851d082502ce9aa8786805f1fe458b4029805e00a4059848122d500be017802907b6456a059c02f00520f6c7934029805e0d74017831f00523cbc0a4812d01a6054c0598199010a2e245c588531719034e0178f2f0052493c90386b7202248ac04280d30efa156410b81d10dde2cf40ad834881a7015c13883dc816719ac0a984d700ba123c3208467094500a679780290cd61a543278823025a01548998167206900a6797802f025a034c81a924f1f0e00a48c280b3240e48ac864856902c2202441291830f160c1a059c149249e3e1c7549161230a13040a984d70bce02cc0e8855f0d46115c2cb9089260e3fe40758b7a816705240699035249e3e1cb23800b01661a8c2db92511ff203ac078816182ce44ca078d3b3072e2d02059d647001a002c93790c9249e3e1c8b091850b26165c2b390890f2649448c1882b1ff2085c33180eb00ae02ca069cea9025a015636386b6805f0154215834500aa1a5c19896c702fa05841e081491d523fe479796c702fa164c8e591df0d2e00bc07890e921124454106877d219201742a386651012034c9d9826f0b46461402f834111961e2c901918303760bf46e44161823e08a40b091df00aa091c3b9877d16e6254c20782b327660a1a184c05716690aceb63855b16fd0a1e02a869706623fe48fe80092d8e05f48e591df0b6a2dcc207842b050e07340da8a29064e0c8c10e4287a1d62cea123c3472d8d08a60b0801d2d8d05869d9807f812a2d0202ac07f22f2452c02a807f02c25b1c8fe80092c8e09bc26b80ca81a7) (q (ReplayFast.packedGroup 6 0x67c0f387a7076e05dc039844b245618dc25f85e7015e169c16b841f2d460ebc2348430815f01040008153245658440148a19104e0fac3d040738ab6069413481d1182a09b494e406d825a047c0008153240e007c0bd8fb30d6e21bc4ea833f0ab6049c31a80af0bce0ef41e1806d257216cc8ef8acd00a20aba036c3c3077a010400f8001017601b403982af0eea0a9205dd1f302aa07441ac8e1a815f18d42f28301086a4bec0098237270e08b490a83c480830104000801f02a650bc1374041815e007c000851f05ae0e140a987450082010c13e844f011a26f433a84b703c6019c37c827f03d62b444b8864b127a195a020c0af003e000428f82d7070a054c4878195017626f4020808d03c6019c51c80c9133a586c6d7820f121a03b413840c99002192c1c981ab0191010600080af017626f400f82d70a3e0e140ca890f007a01041a4890d01da09c43b78a39228a080c4008b11101502ee00f800105ae147c1c28195121e308c068808d25ea003448680bb01da07844fc8b351472092c35340d180020eec0be82d7070a308c0a981e300ce28e4154818d1c7e0ba42db8737021a10843da8dfb0e4e0c3a057c01f0002147c16b838502a620240a786cf01a2061c14881c902fa06f404681e300ce28e4154818d1c7e16dc2d98737015e0c646d78ac3030506f600f80010a3e0b5c404814f0d9e03440c383850522072457f817d1fc206f413c81530e8a002401e8041007e30544868e3f01da2dcc14583b1076a1db415586530ede1a9c12584c906860b220e4c01f00020b5c28f8385037a09e43a28633027e06cc04692f500820d247aa904b09be421a0d9c04f00ce41e4011907d1ebe421a0c3c0010d9e054ca1a86af008609f4227899f0c721f240c381b2837b054c0008195286a1abc021827d02d6023435180671569034600086cf003e147c16b838502a603440ca86af008609f4227808d02221f2403381eb030f20c4043c38f010d0346000801f01a22e74594818702a600046d786cf029e007c28f82d7070a308c28782bf17822f1c25980ad2d3a24343cf804304fa113c41888270c720e3c403418797862c8c15f8b9681a3047c118800707c60e540de8ca129320a2a00fc1530002039c08f801f030e0ac40e48095171e0f8c13d828b001201ac06886cf052250d412e844f0f021b8c31a874281a3061c00f8095171e559c06883cf050a0ae442b8baa850b00040a9827b023e061c00f8095171e0f8c145806900d6072415880e717862e7c7f58fc508ae1dcc088827d121d09ee0e4800104f603420c3c095003e2f245fd818683933584068418781a2054c0c3801f0002021428781051136246c0e488c318020e0c42b949d1806559c5ce41c9912e24e4073814f18062f6ca968b9d05ba3f320c3cbe7003f00040a980d1010a143c0c388551ac2072447b9275020a34546ae8c7d186a225c05683c913de235c580801f1b1507260688d61030e215400080850a1e559c0e492750c0e041468a861301fe225444d919312360a14178841319c60a7c65c41c981a235840c3885502a6000404280e70a1e0ab430a94e7116e226c43c810101460a5c0e484550a0e12cc63882b91a150ab66e88d14852f0004068808501ce044409f82e483930ac408f815300020f8c0cf93692d46243c14583bb0eee55ec57a40d19652054c5b980010a1e061c5af8297166a229c5bd8b45116e072443c838306fe0dec0688b8b16922d445c1829f8d9e288214bcbfb07c6559c0c3817302a62dcc08f80e70002143c4538b8d16f62d1445b88bb0c2a12cc53488790a9e141c0688455170605f416e875f04ba0a6c148c6cf121d09f61dd86ae84f702140738eda84e709cc13d82d71e0509ee59482bf173a102c78882b1012a374c0a980010462001c1f1919f04ba32841ca87770846477c0724273812a2f22131c4af07b2051a122cb41045202147788261093508e60be86328467366c6ca885b1a3907ce8ef8ef91e623bdc77d8f2d1de23cd432d81d58e9a017a0ccc1990fb906763208ae30cf1066631a91f315ea48e20c9d1cb0cf211b209dc6d7155d02ee0be81d4813f487c1a3401796222cd4593801716ee2ac45ae4017862a56548c9891502761ebc5ab400f978a1bc46334005801e0014170838d013e57d4337829e800b003c0028017071e57d200bc00103f2166c007944301960eb40b28609001e1b340a78001071e20bc1e887f515c20ac416b82dd2a1e3d8405d82ad03261f3c03d849503fe005a0c9c1650c1211d40f9814700f6005e001801717f63fec0cc81931fb23efc7ee8df51fad06667cb8f9b1f2237d47ca419386063fbc2808cb8802f1ca45a38193003a31847fc8d35002e309a0c9cb470e52064c5c68c031b16312c4cc8cca8327230c5fd8ff9002e2e7459a8c3516e230ba00bc6f5048a2f6c6ae886918e1001600786cd00020e3cafa882f2cae1fd40028165033a16b2002c14f0d9a0e3cb2b882f0fea49b4afa8001243e064c0a586c50472001446780170bbe1a2c1e8877f02f205fc67d82ef06520f141058363066d064e3668001243e0d1c2d6410b82fa5472052c077239a01d41b8408f980618546c54037a43e052a00ec09516bd003e0078001045e053c08f815d012a0d1c0a586330bba18245af8ba7171a0f2c5a88b2906f6492420c88b30562) (ReplayFast.packedGroup 6 0x36e83e847b20f1013e39f898701ca08541cf933b029e4bfc009803f0002013c484859d0d4e195406d8683103a264206dc0e525fe01a48a0832f21c1013e46880e525fe01944878069009e024406d914121c200d40d4813910e1036e04888cd1126232c901847b08ae437485b81a90cb600cc436925f028608fc06d82790805053e07292ff00ca243c034804f218e457c8a4908721ce069c332803b12d2232c4688925240651840dd823f05fa2bd42b48437098236bc09c890d012221c202dc095137a03940ca8215041607fc1cf8153029e19a492e819114a6243c199805b205211ec817405b82d6450485e90e121461a1402d94d482d711ec341845b216e437413b932482a703948af90c7229240cc87390a302c622f4843873f24ba4b441998a52829f053c23d8334829f41e40b1902882270ea45fe410f8222115c00f410d821a09242e0410d846a429207ad5671146107205dc0c1017503ce0a882d881d72fec4b8400d8982003206ecccf06823d2c0798ecc81af0aa41fe82a7077e08dc8d58a3e81a33cd423e91668177045c0d78e052dc902be25383a0805f02542e5802f000a0caa018c67f0ed61d9c840402f815e2dcc195802f016a26f2017c0850b2600bc791851d003d00be36780bb02d600c401740bb8d5e0b3c1b7863b157e376c41340af80020254195409d8da6051a04ccac3051d025e1bf83f8810f19bc3bd40738a4649d2037c4d70bce06fc9e5406d8d2e0172030c6472cf501365a78b60803f000408f809502ba0d1c4de801f1a2a2f9c5bd80110706215cb578d8b2326559c48a949d1869007e6c4814f0002047c0a582391b1200140008593003e00046c4822f008252542c9811f0296177c002804d2d8e4d54237937b02ee1dfc004882715de53dc2c38051ad8e3ebc9bd93551df2376425481f2809b01042c98001023e001402680310d9e1092018c001045e001413a8e45256e3d84018842c809b0004020815d000a1d1422284470092147c046925d0d9e0acc488804f071e08545a7905d20fe41f484380f50a71012600083668083164c002802f08fe1b3c0008005028e010c06e897f00630854418402f800a000400fc6c30d9e0b3a008c3ef17cd003683691292262449489a80610e9e13f2005c5470003057404a801f00020104006800b002200bc16b86cf01ca477c1e9811f044a08840be8395005601240eb402f80220034020802f0d9e0392017c011003e00048ef803100de28e44cf4011803e000401791df002200c403782d7055100c60a980012686004c919402f8022175c2f0800b001a010400080e50eee1df40cb81792766011c14d86a32d460a3c04e925080230524000800d008200c4072877d0eee054ca1780110016007c9d980470d4605f414780b91306043c3d1802f02a900c6008801f023e00c409685e6806300048ef83bd0786014416b82a680230044005800d0082007c0a980010baa176c2f1817900622bd402691df038601c42358a39063e00a414d85cb0826021448e8beb019a3d142648ed6809b000407287772766011c08886bb0b7615841b04031801605e4006804102a6000401880e5285e1ddc3be93b3032e0a6c02396a30222038c35d85bb0ac208ea018c00b02f2010400f8153000247fc9a182d723e6477c0898781128e4f140718131046e00c4ab393ed28160c8c1114031a35250c2008c00b002200c42ad857f137a010400093ed008e0a6c03a808500d900c6096816b00160034020801f02a600042c48179025e179c003883b009a00c42e580850052373c2648dc6802300340b58041001600442c48001025a49542f3883b025e2924aff8552802300042ad89bd08de03943bb93b3008d002e005800d0082007c0a98001002201cc043877d05a603948ef8ef900ea16948f9817d0c7e047c05788050132030c2f38097077a0aba057c11f033e47dc1d883b52d020aba04dc11f23ed021e00f8041001a004403987a3010e038c91095f901362fc2043c011003e010400680730f46002c0a980010552251c072877703f602bc1d883fd0d1e15240cf407380021dcc39c8ae301c900460068041003e054c000812d029201cc00880870ee61dbc39c80e523e611b48ef805100260634919819f0bce56dc2b08007295e0d82043c011008201cc19b800d003e000404382a8815f2b4c1559409076a030c0cf4011808201cc19b800b001a007c0008011017602bc043d1df010d02ee020800d0022054c19b800b0762067c402928300e2007c006804101ca1ddc06b40af82a60a9c55583b5100a067a008c00126be0042039c2d7003d002e00f82d70082002c19b93c50012003400f8001128e01cc043c20501c9002e9e2800900160034020801f069230541fe8149010e0784039408782fa054c000877d0eea03948ef86e90b4a411415740738002251c15480118ee60392006c01100960032008c1530002004457589bd0082404422792050cea4ecc0238831010e209a036c01f1de204fc1394047853625dc209400d82a600040088aeb137a010400f8047278a0d240cf87a707660ec4006844900da1c2c07596090ed901b6143876c801b011c3d3811f00162bcc006815300020044096844b015e18dc9e484bf23ed00460a9800100da00440238153000201b400893c50016047c579812d240e010400f82790e8a))) (q (ReplayFast.packedGroup 6 0xd6c015c0010a8e045c1c7817d02ba00ac2ad808303da38540aa93811066139c26b809a810700ac0008547104234fc0da883f010500ae1cb8001072a038410a802b10421fcc9f691f3168208cc57a80851ba63b9c79980830ade3c6a015c05502fa038410a802b02ba06741c78395072e209c09a879f000e050c08e8af51b564e040bc80e3071e0e541cb80b9021b2d445af8ba7021902e61c78397010a02e47788ba7017d050e0008547022e059c27584db02fe256c0148c3d168208cc8d9808502863b9c0918cc682cf00042a3811723be060c3d383b1076a1f7431a91b306620aba070c02b02ba05f40008547022e0e3c1ca805502d603843d3816726de4d14ac7882704ae18d461e41678002151c08b816b005603840c18167076e48e41cb8055026a020c07840e180aa139c32680e082d705740008547022e0e540b5402b82ba00042a38117072a0ac4015816b95ea36ac0bd91f30516038c3f98947026900ae15883970002151c08b91df072a015491c89c502ce067c32684db044200ac17985a3104d059e8ef83b1076a07a40c6414f82d62e2209ad1df00020e5c02a813501e20b8c0d08220826b015441380010a8e05f40ce839528fa0662086c701169102e61c78395072e0dcc0428ef12d4602e405fccd1027a2f2205cc0850aae10340b8891880ab02e405f839702fa01540ae803680ab209410d82110b761b3c10b86bf0c9e02140a780550016057409a405582fa25ec02a81a5245627d426b826500521d840868c4681731b3c1cb8825171202fc0be81670a8e045c0c980b882cf07c45a0414f842e3c0a09ac3970d9e0e3c412837301722e2404293ed19ea03dc09e83f320c6062c6c240bf842e1b3c1c783970436209441189bd2d8e02fc09a815903d64fb43b087550ed60354014861d211617fc0a741359046209410d838f0d9e0e5c4de96c7017e1afc10b8165026a02140b3854703760e8c0cb41bb822e064e27288491681059e0fc814b0742045c1eb4135826a0c1c2a38f22826b045c0a58f030ec20e8c2728028817f2e2404281670e1502e610b821b072e1d140be80b9026a26dc2268697032602fc70289c4826b1d8401440b982fa208c0cb91cb23fa16d40048477072a2b0a045c17d011602e441387f3072e1d140dd851f26de080c0ca890f168203dc16880cd058a0af409a41bb8e8a03840728b410ece1d843aa8085005251c479c40b98e8a02e48da91b3072a1f7205cc11702960f5427584d90cde30f419181e6811706d4412882107760384045876708e5022e0be81c5017100960458089004906e66ae80ad16f506ce9768fb3033d06a612f826a834f03a48da83fd0d1906463488460830f16bc18d41778d362084982416d8b46473a0b1d5652845032e6c288611a29008e0b1880907ee046406589bd0296059408986691f5e04fc011825520fd058e4048b3d010a058c791416b988e0afc69741638a8a2cf20adc533060a360a0a9c075253104ce04a881d10260e0c1be8cd1070232ac0998153000205f417f814a82a720241fb8d2f03ee143c58e81530ff645fc50886c100da06e44578c6a82a7259c68e83f10f820b1c33786e7108e20ec0d7871518721b7c4288c2714da17bc05682c317922b6c7098c6a82670e0c1be8cd1070232ac17783731a4204cc0a994a318d6258c45d815d2b2a2f220a9c13312c622ec4ae895107060df466883811956204c40e880906e6054c32086470596056a0a9c15d179234840a98b1d2c3a34520a9c15d17923484177880902a634742a883df02c60c7c91f9595018a308c63541639a3a202469a86b12a65054e4b3815282b70fdc0a9c153053504ce1c18d21070232ac409881d02660fdc69789671a3a05741d2859f0a6904ce690813302b604fc0ae8bc882b734841f6810f0da2421a099c0011a4204cc0ad41539a4204cc000815302b70fb408786d108aa45a40a38d15244613fc7fb415392c622ec0ae8bc92c3a007a092cfa71fb6058c7cc403b812a19a403485bb040e084c10d89bd024a05b41b689130076207c127815a80770ccc0b6836d20fa41e4836904b20aa207c01d92d1098a4232092c9bd00d2081c109821b04320564092907d20f24174825905508f2116401d866520fe054c4659203038e429ca3090891eaa08fc2758dae82a74d949668279152904964de812501aa429487a910721fe434c332837f00760e220a7d07d1de211f483c4149837e138a0a1cf310e8e3cb209cc9f5276502e60a380e503a227d49d980b9028e20bc0008142817303940a380b90bc64bec0968149000204e40a7815301b6209a0a9c391091d053e09c80b90bc64bec0a3812d01ca05240008a5d104e050e04a848e827303940e883a681b70e5452e40c99d4e374c2418e9080df045c7d9806f10762ccc418838f02b208a47194069809e044202dc6db010d013e072815d0cd2016c1a783f5009e058c1cf838b072e0322027c2cf01ca057433483f500b60d3c02782b1000204fc06a80690225035609f81411766091c162888680d30394404838f073e20bc0b183f503660d941fd405b809e0b3c000811101ca4cec1fa813f02ba4bfc032890f056202540bc890d01da2e244438b1f05760b044ce8b18809f0b3c0ca80e5012a26f402d820b01ca4bfc034933b042a0e7c0a780db009e03544c2847b21c1) (q (ReplayFast.packedGroup 6 0x3dc114855120fe3d54077923e809705f44de804900be015c0b280410c3a0c1c0438825013202bc19b8955009625fc0bd82270d7a009c5a082290e3d0266024817d137a021c02b816500821284369803a810f00c4417405f809201c4369805702fa26f4020817d00ae01240b2808127da08a41f484a10075015e024817d02ca176c09693f300be00ac02b81a304b601c4025901102f229ac0438b41045241fc1f48f550a3e03bc7d3405782fa26f4024812d00be1f2402b86b50c3a0584043830504a9021e01582b280af05f4024812d00be00ac0b293f30ba6176c0a382cf00ae391422782b30451017e0b2817d009204b49f985dd0bb600144ef830700bd01c60188830809304b4024808702fa05943698349094a026403896b281330124043817d02ca1b4c2d5815880e305f40b280710092021c36984a508762adc08a801b02b20014130838f02fa05944478067105e49b41b187f5081202643ee87032765026691c81650bbe0f7c0f390150b7e27cca76820b0dc6271419283791f9901c6024808702fa05940ac8349013202740a880712d66209c1ac883081330124043812d094d02360be81650161021e0be8165069219a4043812d015d021eb23897f010101260b2817d02b20d2431880870cd20234024812d005602bc0a38137088a161cadf80ba809304b40b2817d02b2021c33480490692023431893f3015e051c09b84450b0e05f40b2866900560564415817b048a1a541af836313e60b8a046c02b27e6176ca4a81cd247204b40a393dd0d9e2d040428f231dce3c4477b85330c91021e9f9816502fa05641a485db000a021c4478ab70da60e3c18b94830036045424f843f105e0d8c204808d033e5524061408d860e0f8c39186ed22d5022e2ef8258810f04b404e408386fe2eba040c02b106101c624e922a80df0b4c1204055823e09841a4815725320d54152801b030608c4061405191c24df4043883d27da3834a1f4043800a000404f89bd007e559c021851716522e2c5af84171669010e5ed8d0b1ae6105c617403f868a172a018c0950062057402189bd007e014401584af000a3764025817900aa017e114907e80ab320491095c480a30dcc00e8dd916520474440403f806205740158043028e00141b9803f276651c40288b890ea61d948bd4051806205740158043000a0c1c397837328d200fc25793b329da1e9c6409221071e00f4040404d8eca204201ec03d048d00fe18389bd028e2d04114803f010203e403892831ea9010e0ae809e80630e3c1cb8030807b148c0264031807a07c40b293ed0f724fccabb8215040607dc4de802b000a010ca3e8031110e035402689ff048d00c601580050062053c82e4043a76619bc4de8307143616b488589cd03b2035484180ab00621534829403d80f600ac0028373016a18cc01e8397007e00ac00282f920fd00fe5a0824302ca03dc83f908702c61d940668d84807b18cc0ae81aa80570154015803d028e0b3c10a8043072e0e3c99c808d1222019c01f89bd00ae0504028810f0f1210b48ab8b5109de03bc1f2405180aa00ac01e8147059e010c0468067072e00fc02b838f00a207e40b293f30451015e0e5907c80a3010c228897f0e9500fe02a802b007a051c1678043054100f604a83950056015401e80e500161394273800100a2001c952835d09ae047c064812d27662d0406d80851e5a3bdc76596d10eb20934622403d82ba147c02a802b00a208541cb839504060574107818d007a50d4ae9803f008602340338001023e060c0968fb30132209c037800a807f139c6d7403d80a2080c10a818d055201540158397072a0e3c0ae800100d20ad401e808d00ce2bd41fa828f0b6e17543da80f70156060c09e8daf011633d201ec03f007a067a028c05102ba039a028c0010056015402880e50192002c27284e706ba04b402b841505c60e540a4923880a3014410a820301063f12028c39700a1015e20f95a10c850146000805500a2083c10a809b286a002c273805f00ae271460691130eb2445204dc395005601540348195121e100c15a8b4501da243497a817900ce0d3c2db882110961644119856f024648e437f8cc680a30144041c00101d1017e2728e3880a300ac02a80010a8e039400084e509ce2d1404285c31db63cc42218f2080570154015805100020e5c02f80830136151a05cc7dd0ace121204dc001135e3be47d7935526f603c4a3e88091682021478d8f2d1df63cc47788f350cb20752041c02b072e0144533800100aa2024583809b09ca139c236935508de4dec31a800908a256645a0808503e60824ad0405f81062c1c1cb8051000200ac02a880908da4d54237937b07a618d40048827041211443e2805f1681026e0058050810700ac1cb838f072a014402a8ef91f5e11b4237937b0c8200540048827025a29dc04187c51902050a041c63303561e5202fc08503e5014604d802b00aa020c257805f08de00249cd80b926f6045c404814b104e05947d987c500a208241cb8244817300ac236864126f64d5402a8083095e20243c2882704123ecc028405f8056020c0148055095e26bc77c937b03be20246ec80b909521d6c32a8f351df6017c778409b80aa098c041cfaf005705f4015808301c201ac11792f525fe026a070c02b00aa098c01582d8817310c4796408382fa) (ReplayFast.packedGroup 6 0x5f44de8801002e04ec06e40098da204b40be85d3153a1e1c0098147095e01dc23184110d3a1d5ca1294ed00121d0c085806f031a5744a7b4013825a1b443c3837302fa26f40b2807b01b2269414d94ed01f603140098d3302c60bda009c17d137a05940b186d91791003e00981510ba6177427b80c109e2000c9d9848f000a0dcc001817d137a0594368878905ae1dfc41b872917264df41f5829b0dae003c6124013800a000c09693b3091e1b443c482d70efe08540a3869d0e8618dc0854005800a004c096801b0da208543c48013000a006c04486d1025a05f40b285d30bb65074011888f062e05f40b2888f042a174c3c3802d0f4e060c1f1928c805b05940be815906960d442ef817f011a01540d440238026001404485dd0046292c48582828047176c2e9941d000a006c10a801301121b4400f812d1c8a000c0be89bd02ca008c3c38463007e12949f687bf00b6161c40180f501d5008e002801b002604b4001817d137a085404486d102fa1e1c231861d10020d4c34d802c8037000c2478967073205f44de8003000a004c09681650bbe08542ee85db13be008c00d830704064fb41f3821b041e022401884a50c3a161c0bb8353069a1e9c674825e8063174c2ed8e4502fa057c8e6858b03b2049c298401b860e05f40b285d30bb60564130888f06a2019c2c68387249a211c7f780550035008e0018015a766123a009c12d000a05f47d789bd0436013c006c00d27da4ecc1f381b2801b000c0be89bd01a60ee42094005825a00342578147000605f4002843914ce00540be814708de004c9aa8a67095e228c059877f01a60a6c96295c4802b123c59e80232766056c97695c4800b00342578005000600541838dd908ba123a00ac00d095e098c21f814700ee0054002800302fa00cc208869d08c600c416b873710061e24472842303621c92018c01f02fa26f40b28abb0e860b740ed95b729ca01841f580308067007c13184af02ca1e1c15882d70066161c0218dd880670594073817d137a0fac9f680318c4600c409f8c00806300fc7d24015801a000c0be85df0bba174c2ed880106a604b40a384af02da4dec35087cb002610e498287fd04b6191c00a817b069a00b48a2878705ba08f2016c17d0ffa191c41b8051298100560be8003028e1a849828003002900360968005000605f44de85d30bb600b45b180af006218740198399025e16343e98413001a10e401f403382fa00b45b189bd000a00c430e80af0cd60594073800300661f5c18380bd042e01744df80d680670ff42ef82d7040a279c1b883bf03b900c60be802d16c602bc0b280e700060f0401986d1006100ce0be80030d2a1ff4323880106ae1ad43358cd32372085cb3684390e421612016c00302fa05942e985db005a200425b86b506ae16240198cd32372085c1548439060e2fec7f7403382fa000c01683c10bb6174c35a85890da24dec018c6b70da2228c006402d800a000c0be8165005a04a41cc8205006600c435d86d112ce11b4006403180064b7401840338006174c2ed858914c6162a018c17d137a187403c830712165392016c17d137a000c002802d006201b410b88e515320c1c00d8fee80631874057830708721f5c38589bf0836021431785c6805b05f40b286bb042e1b44472846d01d5006e0b28bfa800b04b40be816506920984002815906a20d2c1ac802d00360d5400180af202219ac0b282170da20c1c0d38fef05520a041bc85fd0c45006e0b2817d02b20d441a58359000a006c016c17d0d2e029200dc0bd025a02bc00693ed27660f9c2c392ed033d0036001817d008e26f2002c17d0036003421c8ef90009006e006816502fa05641ac834b06a20d24001802d0cea161c2278005014a006c1c38a48803705f40b2898f003605641aa834b06a20d244b387a72766022ca399424805b05f40b280030bb6096c94c8075028e000400ad3ed091d00360be81650ba6176c2c5815301c900160968146800705f40b280030a420014001812d0061000e002800302fa00347d7815f093200b2006c005001a000c2b98831066e161c09684ae800b0034001817d0bba174c2ed869708e25b1c24991cd000a125c2c48075104a25542d0924b060d0036001817d001a00f400a869708e2209424991cd00ea00ca00ac003007a00340be812d00ee177c2ee85d3008205b423a8ae110420054035833714e6088a020c82f02fa0594290812d010d00f60be8025805618b2006c00302fa0034b638080801b000c006816527da05f44de8041025a009434b8b630926473403a803d02f208cc11480fc807b17742e984f3060e57145a0403382fa26f4020812d0bba174c4aa85a109e60c1a012c003025a05944188827030e01c2006c12d02fa3ebc238815f1519000e096805702fa26f40b2805f0082012c35a81470006074c01d400380be012c3c8805702fa1ad471684a50cea38840a380490bb6000c0bc94ed016e4ecc3ee80890af20092001c05f00961e4402b817d0d6a38b425286751c42051c41089bd00920594020879f273e016c04c957728fa01143d3870313421c5408e8409021248841cd8003043e0ac41718279021a003404d803d22d23dfc7f7874d006602448ae805321c900f60be8165007a013204dccc706ee33d204cc04b0fc205f44de804900ae059402082331682)))) (q (q (ReplayFast.packedGroup 6 0x32061c98d001903060018d9e817b00041bc40bb8002471a05bca47001902d60018a5c816700040ec40b180061bf2057d653001902b6aee800c815752ac00640a7aae20032052d52300190286a73800c813f537c006409daa5a003204dd49d0019026600194128123000c8fb408d820a0032045c2bf00190226066800c810f00048da407f800246ca03ec0ad001901e6053800c80ef00046974075800236e2038c001191d01be0008d9480db00046db406b820e0032032c1010019018e081800c80c30004390405f80fa003202ec00119e9016e0008bf880af000466340558006179a029c2c300190146162800c809f148c006404d800203a2024c0011ae1011e001814a808b00045fe4043818200f2016c00d00022c8200ec96d000d003600e802d008a4fcc0068b7e805b0004021400d96f601245c58001000605740168047165218540b9804507ce2dcc2598405001a17bc41d8119171255dc9f684330f3e1ee40ec89e10bce153c59a8b490582048c399829d07561742023c001005a01140248b7317122ca45c58a852aee011a022c0010089012e8cf80068093000417d4041800227141718196805b0004016801d080a01049f98b3c808f001c5a2402d805a00040018b89003a101442d8b8d07ce2cf4121802700561afc3f9882e808b10145a0402d8006090c0ae8b83003a2ca45bf8b7b005a154422b82ed2d5d010e2028b3c8083000403f403f8006090a01ec321000d00ce03280670335003e1fe800e8063018c0c8401f803e032a016c61301fd008e0008c468043046459f401b823224c200bc7930d9100561f98a9a8027147493a400f83c20f7c4c0838705de21cc9f38ca6801b2ca41f78b5e8003000c08f80010295002619b8475182a114c0724005803e3612001c095000a000c0be8165002a006c00680e704c200241fe801303c20cf2006c17d137a005400f800d16be000c699800f2c3a22dc49a8021019a000409f8005002e3e9c9098fef08ea1402010c6a90da2021428e845704cd005e006801718d6005400f800f02fa26f45af961d116e21e406686090e52594c0d686f11a16320c6134017802a007c007817d137a00345af961d116a21dc45b8879019a000c699801b027e00140b2860905ae005c004801303c2586c0c683810e521cdc99187e1096e1dec1af8cab2ca606b48d0832d1a16347444780bc801b006c00a800f02fa26f409f8005000605942e996af116a22a40108857070617b4016800d00f60d2413082d7002e002400981e1184608945c68737096e1dec10e402182fa26f400796af232624541f7801b002a007c002800302ca2e2c066802306fe3324177802101ce0984a5140218036000c002800f002a0fbc0be89bd2d5e464c48a801f17160334011837f19920bbc45b889b116600040188c49057e094c6b983df0042324c16b800907fa004c61192d506721f843bd86eb06763662010cb8b003e56146dd83df057e0334000886b04561ca401980210dce1dfc72886d1041a445a010c3df17160afc46b95e904a2028c2f88020806700047e587870da21472018cb8b003e000416e95672ab2324c15c8fcb15de00fa011cb8b02ca527400b8c4901ce324c16e82b91f8d006e00a801f0002003c0be89bd027e0014001816502b2200401196af005a464c5c58cf7122a03341bd96171f4241ac62485171c0235ca00ac00f02fa26f409f80050006059400d801502b22004011802d1b1236dc67b837b025a2e2c291906a805b0e0c83640239a66334451e8af680370014001816501ce03a459e80231a5e31ac00d8d148047008c6db83830019008e0b280e901ce21845418d89003704b494a40158006005400d8b5f07062e2a00dc015001e05f44de813f0006006c1f7838306fe36246db8cc9058a148c50887710fc2028caea8021a9ca366200dc015000604cc6994015801e05f44de813f0006177400a87e119a659bc00d80211a5e309c68a8523058603343b88163247e028c05680850aa2342c1418d1c80430fbcb579193122a527462388611891006e0018b3c802b0ff4002800302fa05940f093df14224d3c1b4834904c20abc17a89f923662adc0ab81cf0e7a517400a400f800a000c0be89bd02ca2f246008b29070600340078113002f0ff40be816500020b5c00481e10e72004c25b833d260a0d2413089f9031a0c34334888f0da24e845a9401383c20b5c1fe817d02ca4f7c1b48261080d003e0b28c0102fa05644008bbf02821e0a006c16501ce2fec7ed400982fa059416b914517e209845ac4005800a05f4004812d001e0034034821b015d003e0be847f0d8500260018009091e04b40078005000605f49f68013042a005c56294ed0f4e0c8c45893ff2399005e10b81468027004c9f68009025a003c002800302fa26f40b285dd143653b451887a706464b8c94881312442070459e4013a7da0024096800f000a000c0be89a528e2004c23886c127fa037c03a88b1002e1c6c4e295e2802f0c1c6ec40138cde05f40b285dd0bb612bca7484d5011218fc9ff838706460c4c0ac81e70236541448580a10e410026096800f000a1b4400493ed11461c2450d810b1c5a2b1434e8786801304b4007800506e6000c0048215158a0b5c16e94ed00260e1c393816501ce04b414d86d70f520082009c16501ce04b400283730006) (q (ReplayFast.packedGroup 6 0x224005802f0966040406688b710f2142c07588b3127222ec0b98a69013a153c2a8810d292a001c613400b82ba006c005803f0012004c22b80090b2600fc012800b00220254086801b005644942059107022e03f40a281131d22184c023850f018a022445b8feb10f2039c9108293052a141c02c84b10041006e008800b022e00242c9803f004a00ac02380951a2a043422b8e91003604240ae80f7003a051404491631fd61d243a68755244245848af910719a21364100829500b200862b38054803b002c04a808700fe1ca40048593007e009468a84570022006c3088117005603dc0448feb01ea488414c89490ace22ec04c8093081213ea00dc095009a03ac8b140118012164c01f8025022e011c008808100d21f2426b897b0b0e15ec04840118d7e045c02380110972136426d84d70f76393a008c03f0d96193c3548009010a045c023850f00aa153c00887e10036115c308826712c2166200dc00b012a006668a801388520012008c117007e00ac365864f00aa004c0048593001602142b48025098220ac3e680b5002e00447908f111e360344773802908b600e432e8437124624ac39f887524fe428c77d81fb1ded004e01f802b0d9615740d7855f0012164c0128117008e139436d8e05002620ac3e68017002200fc01580090b260214012809500820cdc7908f11260e115c68a828d1bc1004e08b804709ca13ac004803f0b26002c0428569004a130404a881f0b1e004c02086671e423b2c78d866108b2116c01a80ef086e0ccc0f0892312663bea009c117008e139400580090b2600fc012803b25fe03bc1ff8032801700fc0158117008e58e400587c52b3205d4040882b09b21a54058401182ba00ea005c0090b2600fc0128117008e04e403486bf07ce009a004c0df001600fc01580092c7202544de93b307ce1c0c01389eb1909002e06f800901fe002c369800927da1e7c9d986e701be0074009815d003202544de93f32aee20ec08c801b0b4620bc1b98021002200140288c351aee06e465c88a105e1008606f8009023220ec04a89bd0026006c07f800b08aa006402a854f27da1e7c00e957702ba143c9f98021021e2e9c01b8beb018e048c39982e7177d00de06280890c2a22dc8c98879122a141c17884b300a20122010c057182e155c5d88cbb01c632d200dc0091076037c04a89bd0232004c064801d01724fb40ae801901fe002c28793f32aee282407287a700f6028cadb9283021e2e9cadc85b70fc22084092801b0112020c063806b1136246c178809b1721006e06f800902ba55dc002805117ce338c65c813d12ad006606f800901fe002c04a89bd27e655dc41d811900361c140f793b50042379c06089eb08ca16dc5048018803b042406f800901fe002c04a89bd27e655dc41d8119003a1ca40758d1d006e057400980550a9e03cc6558d0b184e2f241e680e2806f07bc0f28718803b025468a80df001202549f99577107604646558d1d1a160074613815d00260f345e480550a9e038a00ec0df012a342c00480ff0a1e55dc0ae8bc9000e0604635401981721e9c07280671aad004e06f800927e655dc9d984cb15964fba004c0df012a26f4004801301e60574027809501ee022430a801d007e02140748c6b006e02ac0528cd1112a557c00c403780a6010c613401d812a03dc30a8089009e00bc5428c6b006e014c3aa8c27015e00744a488bb012500de04a8d3501ee022401b8007184e03b4a89809c806f025407b812b017e0364051807d0642309a009c009012a014442d8d8b009e057407b808f07de031404480c301f622dc8c980a3007e226c43c8915005e03b43d682f1001b312c64a8321199500260848095000a002401f808502ba03dc1f7800d005a010c0004009812a0014009815d0011004e044815d01ed002608480df012a26f407b83ef006e002c046802f0202028445b88b52326226c454891500c60ac4205810f00ba04f4065800900f6019400981688197001c000400981be025401b800b137a043c3698aed072a2afc39d95530a0a0c9c004406381ee0fbc03182f1014601f402b832100450236080810901be02544de802d023e057402380f7017a032c00580a1116e464c44d891500c6023417880a300f6015c0f383950da6043caa981f5064e32a2050c0a10009042604a807681e7025468a40df812a037421389bd02ba01b406f81071b12045430a8089014222dc44d887901e6029c0518d73007b022454280ed192600f462440f380a21d545b28d0881bf51f4079810901be041c08a8d890c2a022407d411587de34ca068c0d122a1044e0db805c821f1b4c2a5408b80a2022c01140b9a7e6286a009c3df023a028c0cf400d80260032001c00301710006000814e80e701cc006410d800208ca01bc003006d042e16d800c821300040ad800c820f0004089403b800200ea082c0010615040e00082288203000418340ff800607c207ec00105bd03de00080f681f7181c00640f9800207f207ac1ad001903c60c7800c81df00040a64085810a0032076c253001903ae0008a9081d3218c00640e386d60032070c2a30019037e006800107c10376000848e81b700041fb40d98ee20032049c0930019035e0c4800c818f0004063800c81ab00044d540d3800229f2066d61d0019032e00088be8193000ca1640c5aaaa) (ReplayFast.packedGroup 4 0x24e430a85ef002a279404f40098006025400f4001800201440298c26800b2024001c15d0006362404a8003020e002c04a8009023e011c002850f018a04fc45b889b001a014406c80a3000600f2006c00300d9002e04a800d0012184408f8047000a143c001800b0092016c0a883ef010a03ec205816280170254002800300a2041c1848d73001601ca006c0030112041a005c11f008e054404240059a66000e0ae8005001a55dc08f800b012a00242c993ed27e64ecc3e187b90006001c02680eb01ce02a47fd400582ba00440028051001a55dc65c8009012e2f9a008c01100a20034abb811f00160254004859302ba4fb49f993b30f861ee40018007009a230c0738bfb00261e9c05180bb014e03547e94013801a4ecc00485930016047cabb93ed27e61f0c3dc80030e0a20ec00b8dab097e0152001c83b0166278402a8003002e330a008c00d2aee002402b815d0022001c045809700890046006957700ae0dfc1e38009009a039c05e807101c2034c7fd400d801600bc00685f30022216c41a8095003212cc004861102ba03dc0b980c50fd222cc086893911de02742a78023292a001c01680f8801b004404a8019001600bc004859300ea01440ae80f702060fbc053879d012e028c03e800c8023025469a809500320024308815d01ee))) (q (ReplayFast.packedGroup 3 0xfc085400b80062184668800327da2184004952f027a22d4480800b0fa6214465580b701e2252c22a81110fc20742005d3b30dce000c004952f116a22a445b8879116624e445c813d10c204cc04486151516214468e8b650bde0bac00a872b0e5a05bc43e809f0242017c03c842e800f01dc002800302660024044861507de031445b91931136238c43c89150136001c02e80dd004620eca3e804b020a0124038802d01f612cc056840d0a0e028c1ce87a70512047447c8030800f0014001813307de00240629193122a026c06e802327664fb438d86e70092002c03787d300ae001c01683748017000c00480c51166) (q (ReplayFast.packedGroup 2 0x2402780890c2a061441d93b327da19bc005800d10a22a14635804b07fa018461380010c8e1b7436f807d00aa4c0406b855b0b3d003600193b300164fb408f8861001251f461382b718d6011c002883b019e13ac3c987a70e2a15fc00b800f27fd002e00188610016334400180092a5e22d44548133027a) (ReplayFast.packedGroup 0 0x95000a00040ae810680030254003800301b60014001811f10c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38101 : (runProg 6 (evenMask 217) (s38101,get4 s38101 0) p38101).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [12, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6103 := (m.poolC false [6, 9] [60] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6511 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h12 h44 h63 h64 h72 h76 h78 h80 h84 h103 h108 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s38101 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3048 u127 127),Z7159,(R u1 Z3 1)⟩,⟨(R u84 Z1022 84),Z4206,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u93 Z1593 93),(R (R Z5311 u63 63) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6124,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨(R u12 Z152 12),Z3352,Z7371,(R u12 Z152 12)⟩,⟨Z1155,Z4535,Z1155,Z1155⟩,⟨Z1825,Z5574,Z1825,Z1825⟩,⟨(R u49 Z2577 49),(R (R Z6543 u44 44) u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3575,Z7646,(R Z375 u16 16)⟩,⟨Z1316,Z4714,Z1316,Z1316⟩,⟨Z1987,(R (R Z5716 u63 63) u127 127),Z1987,Z1987⟩,⟨Z2764,Z6821,Z2764,Z2764⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z3767,(R (R Z7823 u44 44) u108 108),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u12 Z1429 12),(R Z4890 u72 72),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨Z2179,(R (R (R Z5831 u63 63) u103 103) u127 127),Z2179,Z2179⟩,⟨(R Z2888 u128 128),Z7011,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3082,Z7243,(R u65 Z31 65)⟩,⟨(R u84 Z1038 84),Z4328,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5459,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u64 Z2449 64),Z6220,(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨(R Z244 u77 77),Z3401,Z7502,(R Z244 u77 77)⟩,⟨Z1192,(R (R Z4585 u63 63) u127 127),Z1192,Z1192⟩,⟨Z1860,Z5601,Z1860,Z1860⟩,⟨(R u113 Z2615 113),Z6616,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u12 Z463 12),Z3620,Z7691,(R u12 Z463 12)⟩,⟨Z1348,(R Z4774 u72 72),Z1348,Z1348⟩,⟨Z2039,(R (R Z5742 u63 63) u127 127),Z2039,Z2039⟩,⟨Z2783,(R (R Z6849 u44 44) u108 108),Z2783,Z2783⟩⟩,⟨⟨(R u80 Z813 80),Z3840,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1472 29),Z5225,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R Z2214 u44 44),(R (R Z5856 u63 63) u127 127),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2949,Z7057,Z2949,Z2949⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3158,Z7290,(R u65 Z64 65)⟩,⟨Z1096,Z4402,Z1096,Z1096⟩,⟨Z1753,(R (R Z5502 u63 63) u127 127),Z1753,Z1753⟩,⟨(R u113 Z2512 113),Z6404,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u78 Z293 78),Z3491,Z7534,(R u78 Z293 78)⟩,⟨Z1216,(R Z4623 u103 103),Z1216,Z1216⟩,⟨Z1924,Z5644,Z1924,Z1924⟩,⟨(R u84 Z2664 84),Z6713,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u12 Z522 12),Z3679,(R (R Z7734 u44 44) u108 108),(R u12 Z522 12)⟩,⟨Z1380,(R Z4823 u72 72),Z1380,Z1380⟩,⟨Z2070,(R Z5766 u103 103),Z2070,Z2070⟩,⟨(R (R Z2838 u103 103) u127 127),Z6889,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u84 Z922 84),Z3889,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1495 93),Z5259,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2299 45),Z5902,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2979,Z7098,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u64 Z3282 64),Z7338,(R u1 Z103 1)⟩,⟨Z1134,(R (R Z4468 u63 63) u127 127),Z1134,Z1134⟩,⟨Z1789,(R Z5534 u103 103),Z1789,Z1789⟩,⟨(R u49 Z2530 49),Z6464,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3538,(R (R Z7598 u44 44) u108 108),(R Z347 u72 72)⟩,⟨(R u84 Z1245 84),(R (R Z4671 u63 63) u127 127),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z1960,(R Z5682 u103 103),Z1960,Z1960⟩,⟨(R u113 Z2719 113),Z6754,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u12 Z567 12),Z3721,(R (R Z7777 u44 44) u108 108),(R u12 Z567 12)⟩,⟨Z1404,(R (R Z4860 u72 72) u103 103),Z1404,Z1404⟩,⟨(R u109 Z2121 109),Z5800,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u64 Z2855 64),Z6950,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u84 Z967 84),(R (R Z4020 u72 72) u103 103),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u93 Z1533 93),(R Z5288 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2322 109),Z6052,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2999,Z7125,Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3052,(R (R Z7181 u44 44) u108 108),(R u65 Z19 65)⟩,⟨(R u84 Z1026 84),(R Z4223 u103 103),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u64 Z1615 64),Z5425,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2382,Z6136,Z2382,Z2382⟩⟩,⟨⟨(R u84 Z177 84),Z3363,(R (R Z7378 u44 44) u108 108),(R u84 Z177 84)⟩,⟨Z1169,Z4546,Z1169,Z1169⟩,⟨Z1834,(R (R Z5580 u63 63) u127 127),Z1834,Z1834⟩,⟨(R u49 Z2587 49),Z6556,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z406,Z3591,Z7654,Z406⟩,⟨Z1328,Z4722,Z1328,Z1328⟩,⟨Z2000,Z5722,Z2000,Z2000⟩,⟨Z2771,Z6826,Z2771,Z2771⟩⟩,⟨⟨(R Z746 u16 16),Z3794,(R (R Z7830 u44 44) u108 108),(R Z746 u16 16)⟩,⟨Z1443,(R (R (R Z4900 u63 63) u72 72) u127 127),Z1443,Z1443⟩,⟨(R Z2183 u108 108),(R (R (R Z5836 u63 63) u103 103) u127 127),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z2892 u128 128),(R (R Z7020 u44 44) u108 108),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3100 u128 128),(R (R Z7250 u44 44) u108 108),(R u1 Z36 1)⟩,⟨Z1042,Z4354,Z1042,Z1042⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5469,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6248,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩⟩,⟨⟨Z259,Z3434,Z7508,Z259⟩,⟨Z1197,(R Z4590 u103 103),Z1197,Z1197⟩,⟨Z1867,Z5606,Z1867,Z1867⟩,⟨Z2628,(R (R Z6636 u44 44) u108 108),Z2628,Z2628⟩⟩,⟨⟨Z495,Z3639,(R (R Z7705 u44 44) u108 108),Z495⟩,⟨Z1354,(R (R (R Z4783 u63 63) u72 72) u127 127),Z1354,Z1354⟩,⟨Z2044,(R (R Z5746 u63 63) u127 127),Z2044,Z2044⟩,⟨Z2787,Z6859,Z2787,Z2787⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3855,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1477 29),Z5232,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2232,Z5863,Z2232,Z2232⟩,⟨Z2958,Z7062,Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3205 u128 128),Z7311,(R u65 Z69 65)⟩,⟨Z1108,(R (R Z4418 u63 63) u127 127),Z1108,Z1108⟩,⟨Z1758,(R (R Z5507 u63 63) u127 127),Z1758,Z1758⟩,⟨(R u113 Z2516 113),Z6420,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z303,Z3498,(R (R Z7547 u44 44) u108 108),Z303⟩,⟨(R Z1224 u20 20),(R Z4640 u103 103),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z1943,(R (R Z5651 u63 63) u127 127),Z1943,Z1943⟩,⟨Z2668,Z6723,Z2668,Z2668⟩⟩,⟨⟨Z551,Z3688,(R (R Z7748 u44 44) u108 108),Z551⟩,⟨Z1388,(R (R (R Z4837 u63 63) u72 72) u127 127),Z1388,Z1388⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z5778 u63 63) u127 127),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u64 Z2842 64),Z6898,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z926,(R Z3984 u72 72),Z926,Z926⟩,⟨(R u29 Z1502 29),(R (R Z5267 u63 63) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2304 45),Z5968,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2986,Z7108,Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3317,Z7344,(R u65 Z117 65)⟩,⟨Z1140,(R Z4482 u103 103),Z1140,Z1140⟩,⟨Z1801,Z5540,Z1801,Z1801⟩,⟨(R u113 Z2550 113),Z6480,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3545,(R (R Z7613 u44 44) u108 108),(R (R Z351 u72 72) u103 103)⟩,⟨(R u29 Z1260 29),Z4697,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1964,Z5693,Z1964,Z1964⟩,⟨Z2742,Z6759,Z2742,Z2742⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z3737,(R (R Z7797 u44 44) u108 108),(R (R u12 Z586 12) u16 16)⟩,⟨Z1408,(R Z4866 u72 72),Z1408,Z1408⟩,⟨Z2136,Z5807,Z2136,Z2136⟩,⟨Z2859,Z6971,Z2859,Z2859⟩⟩,⟨⟨(R u84 Z971 84),(R Z4030 u72 72),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1553,Z5296,Z1553,Z1553⟩,⟨(R u45 Z2330 45),Z6060,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3021 u63 63),Z7137,(R Z3021 u63 63),(R Z3021 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 Z3057 64),Z7202,(R u65 Z23 65)⟩,⟨(R u84 Z1030 84),Z4242,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u80 Z1640 80),Z5432,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u45 Z2393 45),Z6160,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3384,Z7383,(R u1 Z195 1)⟩,⟨Z1178,(R (R Z4552 u63 63) u127 127),Z1178,Z1178⟩,⟨Z1845,Z5584,Z1845,Z1845⟩,⟨(R u49 Z2591 49),(R (R Z6576 u44 44) u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3602,Z7663,(R u65 Z440 65)⟩,⟨Z1336,(R (R Z4728 u63 63) u127 127),Z1336,Z1336⟩,⟨Z2031,(R Z5728 u103 103),Z2031,Z2031⟩,⟨Z2775,(R (R Z6832 u44 44) u108 108),Z2775,Z2775⟩⟩,⟨⟨(R u80 Z755 80),Z3800,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u84 Z1450 84),Z5209,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R Z2188 u108 108),Z5847,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u113 Z2921 113),Z7040,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3104 u108 108) u128 128),(R (R Z7265 u44 44) u108 108),(R u1 Z40 1)⟩,⟨(R u93 Z1070 93),Z4362,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1730,(R Z5483 u103 103),Z1730,Z1730⟩,⟨(R u49 Z2499 49),Z6264,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z269 u14 14),Z3460,(R (R Z7515 u44 44) u108 108),(R Z269 u14 14)⟩,⟨Z1201,Z4603,Z1201,Z1201⟩,⟨Z1871,(R (R Z5616 u63 63) u127 127),Z1871,Z1871⟩,⟨(R Z2652 u20 20),Z6656,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R Z509 u76 76),Z3649,(R (R Z7712 u44 44) u108 108),(R Z509 u76 76)⟩,⟨Z1359,(R Z4808 u72 72),Z1359,Z1359⟩,⟨Z2048,Z5750,Z2048,Z2048⟩,⟨Z2803,(R (R Z6865 u44 44) u108 108),Z2803,Z2803⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3868,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1484 93),(R (R Z5246 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2236 u108 108),(R (R Z5867 u63 63) u127 127),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2964,Z7083,Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3209,Z7323,(R u1 Z89 1)⟩,⟨Z1117,Z4426,Z1117,Z1117⟩,⟨Z1762,(R (R Z5520 u63 63) u127 127),Z1762,Z1762⟩,⟨(R u113 Z2521 113),Z6436,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z320,Z3505,Z7570,Z320⟩,⟨Z1229,(R (R (R Z4648 u63 63) u103 103) u127 127),Z1229,Z1229⟩,⟨Z1948,(R (R Z5662 u63 63) u127 127),Z1948,Z1948⟩,⟨(R u84 Z2673 84),Z6735,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z557,Z3708,(R (R Z7752 u44 44) u108 108),Z557⟩,⟨Z1392,(R (R (R Z4848 u63 63) u72 72) u127 127),Z1392,Z1392⟩,⟨(R u45 Z2084 45),(R (R Z5785 u63 63) u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2847,Z6921,Z2847,Z2847⟩⟩,⟨⟨Z936,(R Z4006 u72 72),Z936,Z936⟩,⟨(R u29 Z1509 29),Z5273,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2312 45),Z5996,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2990,Z7113,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3325,Z7348,(R u65 Z127 65)⟩,⟨Z1144,Z4504,Z1144,Z1144⟩,⟨(R Z1814 u103 103),(R (R Z5558 u63 63) u127 127),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2554 113),Z6500,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z359,Z3563,Z7634,Z359⟩,⟨(R u93 Z1286 93),Z4704,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1971,Z5700,Z1971,Z1971⟩,⟨Z2750,(R (R Z6772 u44 44) u108 108),Z2750,Z2750⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z3758,(R (R Z7801 u44 44) u108 108),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨Z1412,(R Z4874 u72 72),Z1412,Z1412⟩,⟨(R Z2157 u44 44),(R (R Z5813 u63 63) u127 127),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2870,Z6984,Z2870,Z2870⟩⟩,⟨⟨Z981,(R Z4038 u72 72),Z981,Z981⟩,⟨(R u29 Z1564 29),Z5300,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2335 45),(R (R Z6076 u44 44) u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3029,Z7148,Z3029,Z3029⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u64 Z3065 64),(R (R Z7231 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R u84 Z1034 84),(R (R Z4251 u63 63) u127 127),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1659,Z5449,Z1659,Z1659⟩,⟨(R u109 Z2412 109),Z6192,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3394,Z7491,(R u65 Z227 65)⟩,⟨Z1184,Z4574,Z1184,Z1184⟩,⟨Z1851,Z5593,Z1851,Z1851⟩,⟨(R u113 Z2605 113),Z6592,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3616,(R (R Z7671 u44 44) u108 108),(R u65 Z452 65)⟩,⟨Z1343,(R Z4769 u72 72),Z1343,Z1343⟩,⟨Z2035,Z5735,Z2035,Z2035⟩,⟨Z2779,Z6840,Z2779,Z2779⟩⟩,⟨⟨(R u80 Z759 80),Z3816,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R Z1462 u76 76),Z5217,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R Z2210 u44 44),(R (R Z5851 u63 63) u127 127),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u113 Z2934 113),(R (R Z7046 u44 44) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u45 (R u29 Z3125 29) 45),(R (R Z7275 u44 44) u108 108),(R u1 Z44 1)⟩,⟨(R u93 Z1083 93),Z4378,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1749,Z5496,Z1749,Z1749⟩,⟨(R u113 Z2508 113),Z6280,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z283,Z3465,Z7525,Z283⟩,⟨Z1209,(R (R Z4618 u63 63) u127 127),Z1209,Z1209⟩,⟨(R u109 Z1905 109),(R (R (R Z5631 u63 63) u103 103) u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2660,Z6680,Z2660,Z2660⟩⟩,⟨⟨(R u12 Z516 12),Z3672,(R (R Z7716 u44 44) u108 108),(R u12 Z516 12)⟩,⟨Z1369,(R Z4815 u72 72),Z1369,Z1369⟩,⟨Z2053,(R (R Z5760 u63 63) u127 127),Z2053,Z2053⟩,⟨Z2820,Z6870,Z2820,Z2820⟩⟩,⟨⟨(R Z906 u20 20),Z3876,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1489 93),Z5253,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2240 u108 108),(R (R Z5871 u63 63) u127 127),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2973,Z7089,Z2973,Z2973⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u64 Z3278 64),Z7334,(R u1 Z99 1)⟩,⟨Z1124,Z4456,Z1124,Z1124⟩,⟨Z1773,Z5526,Z1773,Z1773⟩,⟨(R u49 Z2525 49),Z6451,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z325,Z3531,(R (R Z7581 u44 44) u108 108),Z325⟩,⟨Z1236,Z4660,Z1236,Z1236⟩,⟨Z1953,Z5675,Z1953,Z1953⟩,⟨Z2705,Z6740,Z2705,Z2705⟩⟩,⟨⟨(R Z561 u76 76),Z3715,Z7770,(R Z561 u76 76)⟩,⟨Z1396,(R Z4854 u72 72),Z1396,Z1396⟩,⟨Z2107,(R Z5791 u103 103),Z2107,Z2107⟩,⟨(R u64 Z2851 64),Z6930,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R Z958 u20 20),(R Z4014 u72 72),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5283,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u109 Z2316 109),Z6016,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2995,Z7120,Z2995,Z2995⟩⟩⟩,⟨⟨⟨Z139,Z3335,(R (R Z7355 u44 44) u108 108),Z139⟩,⟨Z1148,Z4516,Z1148,Z1148⟩,⟨Z1819,(R Z5563 u103 103),Z1819,Z1819⟩,⟨(R u113 Z2558 113),Z6520,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z366,Z3569,Z7640,Z366⟩,⟨(R u93 Z1299 93),(R (R Z4708 u63 63) u127 127),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1975,(R (R Z5707 u63 63) u127 127),Z1975,Z1975⟩,⟨Z2756,Z6809,Z2756,Z2756⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z3762,(R (R Z7818 u44 44) u108 108),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1417,(R (R Z4881 u72 72) u103 103),Z1417,Z1417⟩,⟨(R Z2162 u44 44),(R Z5823 u103 103),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2879,(R (R Z6994 u44 44) u108 108),Z2879,Z2879⟩⟩,⟨⟨(R u84 Z1018 84),(R (R (R Z4048 u63 63) u72 72) u127 127),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u93 Z1581 93),Z5307,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2358 109),Z6096,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3041,(R (R Z7153 u44 44) u108 108),Z3041,Z3041⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3049,Z7163,(R u1 Z5 1)⟩,⟨(R u84 Z1023 84),Z4210,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1604 u127 127),(R (R Z5312 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u109 Z2363 109),Z6127,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u12 Z156 12),Z3357,Z7373,(R u12 Z156 12)⟩,⟨Z1158,Z4538,Z1158,Z1158⟩,⟨Z1828,(R (R Z5576 u63 63) u127 127),Z1828,Z1828⟩,⟨(R u49 Z2578 49),(R (R Z6544 u44 44) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3577,Z7647,(R Z377 u16 16)⟩,⟨Z1321,(R (R Z4718 u63 63) u127 127),Z1321,Z1321⟩,⟨Z1996,(R Z5717 u103 103),Z1996,Z1996⟩,⟨Z2768,(R (R Z6822 u44 44) u108 108),Z2768,Z2768⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z3773,(R (R Z7824 u44 44) u108 108),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u12 Z1432 12),(R (R (R Z4893 u63 63) u72 72) u127 127),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨Z2180,(R Z5832 u103 103),Z2180,Z2180⟩,⟨Z2889,Z7014,Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3087,Z7245,(R u65 Z32 65)⟩,⟨(R u84 Z1039 84),Z4332,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5460,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6228,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩⟩,⟨⟨Z247,Z3403,Z7503,Z247⟩,⟨Z1193,(R (R Z4586 u63 63) u127 127),Z1193,Z1193⟩,⟨Z1863,Z5603,Z1863,Z1863⟩,⟨(R u113 Z2616 113),Z6620,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u12 Z475 12),Z3632,Z7692,(R u12 Z475 12)⟩,⟨Z1349,(R (R Z4776 u72 72) u103 103),Z1349,Z1349⟩,⟨Z2040,Z5743,Z2040,Z2040⟩,⟨Z2784,(R (R Z6856 u44 44) u108 108),Z2784,Z2784⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z3843,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u29 Z1473 29),Z5229,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2229,(R (R Z5859 u63 63) u127 127),Z2229,Z2229⟩,⟨Z2952,Z7059,Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u64 Z3169 64),Z7307,(R u65 Z65 65)⟩,⟨Z1101,Z4406,Z1101,Z1101⟩,⟨Z1754,Z5503,Z1754,Z1754⟩,⟨(R u113 Z2513 113),Z6408,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3493,Z7535,(R Z296 u72 72)⟩,⟨Z1217,(R Z4627 u103 103),Z1217,Z1217⟩,⟨Z1930,Z5645,Z1930,Z1930⟩,⟨Z2665,Z6717,Z2665,Z2665⟩⟩,⟨⟨Z525,Z3680,(R (R Z7741 u44 44) u108 108),Z525⟩,⟨Z1381,(R Z4824 u72 72),Z1381,Z1381⟩,⟨Z2073,(R (R (R Z5767 u63 63) u103 103) u127 127),Z2073,Z2073⟩,⟨(R (R Z2839 u103 103) u127 127),Z6893,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u84 Z923 84),Z3966,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1497 93),(R Z5260 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2300 45),Z5910,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2983,Z7099,Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u64 Z3283 64),Z7340,(R u1 Z104 1)⟩,⟨Z1135,Z4470,Z1135,Z1135⟩,⟨Z1791,Z5537,Z1791,Z1791⟩,⟨(R u49 Z2531 49),(R (R Z6468 u44 44) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3540,(R (R Z7605 u44 44) u108 108),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1251 u72 72),(R (R Z4690 u63 63) u127 127),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1961,(R (R (R Z5686 u63 63) u103 103) u127 127),Z1961,Z1961⟩,⟨(R u113 Z2720 113),Z6755,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u12 Z568 12),Z3724,(R (R Z7778 u44 44) u108 108),(R u12 Z568 12)⟩,⟨Z1405,(R Z4862 u72 72),Z1405,Z1405⟩,⟨(R u109 Z2122 109),(R (R Z5801 u63 63) u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2856,(R (R Z6952 u44 44) u108 108),Z2856,Z2856⟩⟩,⟨⟨(R u84 Z968 84),(R Z4022 u72 72),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5289 u103 103),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u109 Z2323 109),Z6056,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3003,(R (R Z7130 u44 44) u108 108),Z3003,Z3003⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 Z3053 64),Z7182,(R u65 Z20 65)⟩,⟨(R u84 Z1027 84),Z4226,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u64 Z1624 64),Z5426,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u45 Z2383 45),(R (R Z6144 u44 44) u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u84 Z183 84),Z3368,(R (R Z7379 u44 44) u108 108),(R u84 Z183 84)⟩,⟨Z1172,(R (R Z4549 u63 63) u127 127),Z1172,Z1172⟩,⟨Z1837,Z5581,Z1837,Z1837⟩,⟨(R u49 Z2588 49),Z6560,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3593,(R (R Z7660 u44 44) u108 108),(R u1 Z408 1)⟩,⟨Z1329,Z4724,Z1329,Z1329⟩,⟨Z2001,(R (R Z5724 u63 63) u127 127),Z2001,Z2001⟩,⟨Z2772,Z6829,Z2772,Z2772⟩⟩,⟨⟨(R Z747 u16 16),Z3795,Z7833,(R Z747 u16 16)⟩,⟨(R u84 Z1444 84),(R (R (R Z4902 u63 63) u72 72) u127 127),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R Z2184 u108 108),(R (R (R Z5837 u63 63) u103 103) u127 127),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u49 Z2895 49),Z7022,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3101 u108 108) u128 128),Z7251,(R u1 Z37 1)⟩,⟨(R u29 Z1044 29),Z4356,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1712,(R (R Z5472 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u49 Z2490 49),Z6252,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z260,Z3436,Z7509,Z260⟩,⟨Z1198,(R Z4591 u103 103),Z1198,Z1198⟩,⟨(R Z1868 u108 108),(R (R Z5607 u63 63) u127 127),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2645,(R (R Z6640 u44 44) u108 108),Z2645,Z2645⟩⟩,⟨⟨(R u78 Z502 78),Z3641,Z7706,(R u78 Z502 78)⟩,⟨Z1355,(R Z4799 u72 72),Z1355,Z1355⟩,⟨Z2045,Z5747,Z2045,Z2045⟩,⟨Z2790,Z6861,Z2790,Z2790⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3857,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1479 29),Z5233,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨Z2233,Z5864,Z2233,Z2233⟩,⟨Z2959,Z7064,Z2959,Z2959⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3206 u128 128),(R (R Z7313 u44 44) u108 108),(R u65 Z70 65)⟩,⟨Z1111,(R (R Z4419 u63 63) u127 127),Z1111,Z1111⟩,⟨Z1759,(R (R Z5508 u63 63) u127 127),Z1759,Z1759⟩,⟨(R u113 Z2517 113),(R (R Z6424 u44 44) u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z308,Z3500,(R (R Z7550 u44 44) u108 108),Z308⟩,⟨(R Z1226 u20 20),(R Z4642 u103 103),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z1945,(R (R Z5652 u63 63) u127 127),Z1945,Z1945⟩,⟨(R u84 Z2669 84),(R (R Z6724 u44 44) u108 108),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z554,Z3689,(R (R Z7749 u44 44) u108 108),Z554⟩,⟨Z1389,(R Z4838 u72 72),Z1389,Z1389⟩,⟨(R (R Z2081 u72 72) u103 103),Z5780,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2844,Z6899,Z2844,Z2844⟩⟩,⟨⟨Z927,(R Z3990 u72 72),Z927,Z927⟩,⟨(R u29 Z1504 29),Z5268,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2306 45),Z5980,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2987,Z7110,Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3318,Z7345,(R u65 Z118 65)⟩,⟨Z1141,Z4494,Z1141,Z1141⟩,⟨Z1811,(R (R Z5541 u63 63) u127 127),Z1811,Z1811⟩,⟨(R u113 Z2551 113),Z6484,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z354,Z3546,(R (R Z7614 u44 44) u108 108),Z354⟩,⟨(R u29 Z1267 29),Z4698,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1966,Z5694,Z1966,Z1966⟩,⟨Z2743,Z6766,Z2743,Z2743⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z3738,(R (R Z7798 u44 44) u108 108),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨Z1409,(R (R (R Z4867 u63 63) u72 72) u127 127),Z1409,Z1409⟩,⟨Z2144,Z5808,Z2144,Z2144⟩,⟨(R u64 Z2860 64),Z6974,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u84 Z972 84),(R Z4031 u72 72),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u29 Z1554 29),(R (R Z5297 u63 63) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2331 45),Z6064,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3023,(R (R Z7138 u44 44) u108 108),Z3023,Z3023⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 Z3059 64),Z7206,(R u65 Z24 65)⟩,⟨(R u84 Z1031 84),Z4244,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u80 Z1644 80),Z5438,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u45 Z2395 45),Z6164,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z218,Z3385,Z7384,Z218⟩,⟨Z1180,Z4554,Z1180,Z1180⟩,⟨Z1847,(R (R Z5585 u63 63) u127 127),Z1847,Z1847⟩,⟨(R u113 Z2602 113),Z6580,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3613,(R (R Z7667 u44 44) u108 108),(R u65 Z441 65)⟩,⟨Z1337,(R (R Z4730 u63 63) u127 127),Z1337,Z1337⟩,⟨Z2032,(R Z5730 u103 103),Z2032,Z2032⟩,⟨Z2776,Z6833,Z2776,Z2776⟩⟩,⟨⟨(R u80 Z756 80),Z3808,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1452,Z5211,Z1452,Z1452⟩,⟨Z2189,Z5848,Z2189,Z2189⟩,⟨(R u113 Z2927 113),Z7042,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3105,(R (R Z7272 u44 44) u108 108),(R u1 Z41 1)⟩,⟨(R u93 Z1076 93),(R (R Z4366 u63 63) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1735,(R Z5486 u103 103),Z1735,Z1735⟩,⟨(R u49 Z2505 49),(R (R Z6268 u44 44) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z270,Z3462,Z7520,Z270⟩,⟨Z1203,Z4606,Z1203,Z1203⟩,⟨(R u45 Z1873 45),Z5623,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2653 u20 20),Z6660,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z512,Z3651,(R (R Z7713 u44 44) u108 108),Z512⟩,⟨Z1360,(R Z4809 u72 72),Z1360,Z1360⟩,⟨Z2049,(R (R Z5751 u63 63) u127 127),Z2049,Z2049⟩,⟨Z2806,(R (R Z6866 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3873,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1485 93),Z5247,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2237 u108 108),(R (R Z5868 u63 63) u127 127),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2965,Z7085,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u64 Z3275 64),Z7324,(R u1 Z90 1)⟩,⟨Z1118,Z4432,Z1118,Z1118⟩,⟨Z1763,Z5522,Z1763,Z1763⟩,⟨Z2522,Z6440,Z2522,Z2522⟩⟩,⟨⟨Z321,Z3506,(R (R Z7571 u44 44) u108 108),Z321⟩,⟨Z1231,Z4655,Z1231,Z1231⟩,⟨Z1949,(R Z5664 u103 103),Z1949,Z1949⟩,⟨(R u84 Z2674 84),Z6736,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z558,Z3710,Z7754,Z558⟩,⟨Z1393,(R Z4850 u72 72),Z1393,Z1393⟩,⟨(R u45 Z2089 45),(R (R Z5787 u63 63) u127 127),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u64 Z2848 64),Z6924,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z953,(R Z4008 u72 72),Z953,Z953⟩,⟨(R Z1526 u14 14),Z5275,(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨(R u109 Z2313 109),(R (R Z6004 u44 44) u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2991,Z7114,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3327,Z7350,(R u65 Z128 65)⟩,⟨Z1145,(R (R Z4510 u63 63) u127 127),Z1145,Z1145⟩,⟨Z1815,(R Z5560 u103 103),Z1815,Z1815⟩,⟨(R u113 Z2555 113),(R (R Z6508 u44 44) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z360,Z3564,Z7635,Z360⟩,⟨(R u93 Z1287 93),(R (R Z4705 u63 63) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1972,(R (R Z5701 u63 63) u127 127),Z1972,Z1972⟩,⟨Z2752,Z6774,Z2752,Z2752⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3759,Z7803,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1413,(R (R (R Z4875 u63 63) u72 72) u127 127),Z1413,Z1413⟩,⟨(R Z2158 u44 44),(R (R Z5815 u63 63) u127 127),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2872,(R (R Z6985 u44 44) u108 108),Z2872,Z2872⟩⟩,⟨⟨Z988,(R Z4040 u72 72),Z988,Z988⟩,⟨(R u29 Z1565 29),(R (R Z5302 u63 63) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2337 45),Z6084,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3033,Z7149,Z3033,Z3033⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3067,Z7239,(R u65 Z28 65)⟩,⟨(R u84 Z1035 84),(R (R Z4252 u63 63) u127 127),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5450,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2421 109),Z6196,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3395,Z7492,(R u65 Z232 65)⟩,⟨Z1186,Z4576,Z1186,Z1186⟩,⟨Z1854,Z5595,Z1854,Z1854⟩,⟨(R u113 Z2612 113),Z6596,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z455 u77 77),Z3617,Z7673,(R Z455 u77 77)⟩,⟨Z1345,(R Z4770 u72 72),Z1345,Z1345⟩,⟨Z2036,Z5736,Z2036,Z2036⟩,⟨Z2780,(R (R Z6841 u44 44) u108 108),Z2780,Z2780⟩⟩,⟨⟨(R Z776 u77 77),Z3821,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u29 Z1469 29),Z5218,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2211 u44 44),(R (R Z5852 u63 63) u127 127),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u113 Z2939 113),Z7047,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u109 (R u93 Z3141 93) 109),(R (R Z7276 u44 44) u108 108),(R u1 Z45 1)⟩,⟨(R u93 Z1088 93),Z4382,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1750,(R (R Z5498 u63 63) u127 127),Z1750,Z1750⟩,⟨(R u113 Z2509 113),Z6284,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u78 Z290 78),Z3467,Z7526,(R u78 Z290 78)⟩,⟨Z1210,(R (R Z4619 u63 63) u127 127),Z1210,Z1210⟩,⟨(R u109 Z1906 109),(R (R Z5637 u63 63) u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u84 Z2661 84),Z6692,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u12 Z517 12),Z3674,Z7721,(R u12 Z517 12)⟩,⟨Z1370,(R Z4819 u72 72),Z1370,Z1370⟩,⟨Z2055,(R Z5762 u103 103),Z2055,Z2055⟩,⟨(R (R Z2834 u103 103) u127 127),Z6874,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R Z907 u20 20),Z3877,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1490 93),Z5254,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2241,(R (R Z5872 u63 63) u127 127),Z2241,Z2241⟩,⟨Z2975,Z7091,Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u64 Z3279 64),Z7335,(R u1 Z100 1)⟩,⟨Z1125,Z4460,Z1125,Z1125⟩,⟨Z1774,Z5527,Z1774,Z1774⟩,⟨(R u49 Z2526 49),Z6452,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z326,Z3533,Z7586,Z326⟩,⟨(R u84 Z1238 84),Z4667,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1954,Z5678,Z1954,Z1954⟩,⟨(R u113 Z2708 113),(R (R Z6741 u44 44) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z562 u76 76),Z3716,Z7771,(R Z562 u76 76)⟩,⟨Z1400,(R Z4855 u72 72),Z1400,Z1400⟩,⟨(R u109 Z2110 109),(R Z5792 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2852,Z6946,Z2852,Z2852⟩⟩,⟨⟨(R Z959 u20 20),(R Z4015 u72 72),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1530 93),(R (R Z5284 u63 63) u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2318 109),Z6024,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2996,(R (R Z7121 u44 44) u108 108),Z2996,Z2996⟩⟩⟩,⟨⟨⟨Z141,Z3337,Z7362,Z141⟩,⟨Z1149,(R Z4522 u103 103),Z1149,Z1149⟩,⟨Z1821,(R Z5564 u103 103),Z1821,Z1821⟩,⟨Z2574,Z6524,Z2574,Z2574⟩⟩,⟨⟨Z369,Z3570,Z7641,Z369⟩,⟨Z1304,Z4709,Z1304,Z1304⟩,⟨Z1976,(R Z5709 u103 103),Z1976,Z1976⟩,⟨Z2757,(R (R Z6811 u44 44) u108 108),Z2757,Z2757⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z3763,(R (R Z7819 u44 44) u108 108),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u12 Z1419 12),(R (R (R (R Z4882 u63 63) u72 72) u103 103) u127 127),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2170,(R Z5824 u103 103),Z2170,Z2170⟩,⟨Z2882,Z6996,Z2882,Z2882⟩⟩,⟨⟨(R u84 Z1019 84),Z4194,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u93 Z1582 93),Z5308,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6103,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3045,(R (R Z7154 u44 44) u108 108),Z3045,Z3045⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z3050 u127 127),Z7177,(R u1 Z12 1)⟩,⟨(R u84 Z1024 84),Z4216,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1606,Z5419,Z1606,Z1606⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6128,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨(R u12 Z159 12),Z3359,Z7375,(R u12 Z159 12)⟩,⟨Z1160,Z4539,Z1160,Z1160⟩,⟨Z1830,Z5577,Z1830,Z1830⟩,⟨(R u49 Z2579 49),Z6548,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3578,Z7652,(R Z378 u16 16)⟩,⟨Z1322,(R (R Z4719 u63 63) u127 127),Z1322,Z1322⟩,⟨Z1998,Z5718,Z1998,Z1998⟩,⟨Z2769,Z6823,Z2769,Z2769⟩⟩,⟨⟨Z724,Z3774,(R (R Z7825 u44 44) u108 108),Z724⟩,⟨Z1440,(R Z4895 u72 72),Z1440,Z1440⟩,⟨Z2181,(R (R (R Z5834 u63 63) u103 103) u127 127),Z2181,Z2181⟩,⟨(R Z2890 u128 128),(R (R Z7016 u44 44) u108 108),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3093,Z7248,(R u65 Z34 65)⟩,⟨(R u84 Z1040 84),Z4336,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5461,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u80 Z2470 80),Z6244,(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨Z250,Z3432,(R (R Z7505 u44 44) u108 108),Z250⟩,⟨Z1195,(R (R Z4587 u63 63) u127 127),Z1195,Z1195⟩,⟨(R Z1865 u108 108),Z5604,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2617 113),Z6624,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u78 Z491 78),Z3633,(R (R Z7698 u44 44) u108 108),(R u78 Z491 78)⟩,⟨Z1350,(R Z4781 u72 72),Z1350,Z1350⟩,⟨Z2041,Z5744,Z2041,Z2041⟩,⟨Z2785,Z6857,Z2785,Z2785⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z3847,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1474 29),Z5230,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2230,(R (R Z5861 u63 63) u127 127),Z2230,Z2230⟩,⟨Z2953,Z7060,Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3183,Z7308,(R u65 Z67 65)⟩,⟨Z1102,Z4408,Z1102,Z1102⟩,⟨Z1755,Z5504,Z1755,Z1755⟩,⟨(R u113 Z2514 113),Z6412,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z300,Z3495,(R (R Z7539 u44 44) u108 108),Z300⟩,⟨Z1221,(R Z4634 u103 103),Z1221,Z1221⟩,⟨Z1936,(R (R Z5646 u63 63) u127 127),Z1936,Z1936⟩,⟨Z2666,Z6719,Z2666,Z2666⟩⟩,⟨⟨Z531,Z3682,Z7742,Z531⟩,⟨Z1382,(R (R (R Z4825 u63 63) u72 72) u127 127),Z1382,Z1382⟩,⟨(R (R Z2078 u72 72) u103 103),Z5769,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2840,(R (R Z6894 u44 44) u108 108),Z2840,Z2840⟩⟩,⟨⟨(R u84 Z924 84),(R Z3982 u72 72),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5265,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2302 45),(R (R Z5926 u44 44) u108 108),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2984,(R (R Z7100 u44 44) u108 108),Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u64 Z3284 64),Z7341,(R u65 Z115 65)⟩,⟨Z1137,Z4474,Z1137,Z1137⟩,⟨Z1799,Z5538,Z1799,Z1799⟩,⟨(R u49 Z2532 49),Z6472,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3542,Z7608,(R (R Z349 u72 72) u103 103)⟩,⟨Z1254,(R (R Z4691 u63 63) u127 127),Z1254,Z1254⟩,⟨Z1962,Z5688,Z1962,Z1962⟩,⟨Z2731,Z6756,Z2731,Z2731⟩⟩,⟨⟨(R u12 Z573 12),Z3733,(R (R Z7779 u44 44) u108 108),(R u12 Z573 12)⟩,⟨Z1406,(R Z4863 u72 72),Z1406,Z1406⟩,⟨(R u109 Z2128 109),Z5804,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u64 Z2857 64),Z6960,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u84 Z969 84),(R Z4023 u72 72),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u93 Z1535 93),(R Z5290 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2325 109),Z6057,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3008,Z7132,Z3008,Z3008⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3054,Z7183,(R u65 Z21 65)⟩,⟨(R u84 Z1028 84),Z4238,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1627 u16 16),Z5427,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u45 Z2384 45),Z6148,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3373,(R (R Z7380 u44 44) u108 108),(R (R Z189 u72 72) u76 76)⟩,⟨Z1175,(R (R Z4550 u63 63) u127 127),Z1175,Z1175⟩,⟨(R Z1843 u44 44),Z5582,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u49 Z2589 49),Z6564,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z429,Z3594,Z7661,Z429⟩,⟨Z1330,(R (R Z4726 u63 63) u127 127),Z1330,Z1330⟩,⟨Z2002,(R Z5725 u103 103),Z2002,Z2002⟩,⟨Z2773,Z6830,Z2773,Z2773⟩⟩,⟨⟨(R Z748 u16 16),Z3797,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1446,(R (R (R Z4903 u63 63) u72 72) u127 127),Z1446,Z1446⟩,⟨(R Z2185 u108 108),(R (R Z5842 u63 63) u127 127),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u49 Z2908 49),Z7023,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3102 u108 108),Z7257,(R u1 Z38 1)⟩,⟨(R u29 Z1050 29),Z4358,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1723,Z5476,Z1723,Z1723⟩,⟨(R u49 Z2492 49),Z6256,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z263,Z3437,Z7510,Z263⟩,⟨Z1199,(R Z4592 u103 103),Z1199,Z1199⟩,⟨(R Z1869 u108 108),(R Z5609 u103 103),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2650 u20 20),(R (R Z6644 u44 44) u108 108),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R u78 Z503 78),Z3642,Z7708,(R u78 Z503 78)⟩,⟨Z1356,(R Z4802 u72 72),Z1356,Z1356⟩,⟨Z2046,Z5748,Z2046,Z2046⟩,⟨Z2793,(R (R Z6863 u44 44) u108 108),Z2793,Z2793⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3861,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1481 29),(R (R Z5234 u63 63) u127 127),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨Z2234,(R (R Z5865 u63 63) u127 127),Z2234,Z2234⟩,⟨Z2962,Z7066,Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3207 u128 128),Z7314,(R u65 Z71 65)⟩,⟨Z1114,(R (R Z4420 u63 63) u127 127),Z1114,Z1114⟩,⟨Z1760,Z5516,Z1760,Z1760⟩,⟨(R u113 Z2518 113),Z6428,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z309,Z3501,Z7567,Z309⟩,⟨(R Z1227 u20 20),(R (R (R Z4646 u63 63) u103 103) u127 127),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z1946,Z5658,Z1946,Z1946⟩,⟨Z2671,Z6729,Z2671,Z2671⟩⟩,⟨⟨Z555,Z3691,(R (R Z7750 u44 44) u108 108),Z555⟩,⟨Z1390,(R Z4839 u72 72),Z1390,Z1390⟩,⟨(R Z2082 u72 72),Z5781,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u64 Z2845 64),(R (R Z6910 u44 44) u108 108),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z929,(R Z3992 u72 72),Z929,Z929⟩,⟨(R u29 Z1505 29),Z5271,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2308 45),Z5984,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2988,(R (R Z7111 u44 44) u108 108),Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3319,(R (R Z7346 u44 44) u108 108),(R u65 Z125 65)⟩,⟨Z1142,Z4496,Z1142,Z1142⟩,⟨(R Z1812 u103 103),(R (R Z5550 u63 63) u127 127),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2552 113),Z6488,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z356,Z3547,(R (R Z7616 u44 44) u108 108),Z356⟩,⟨Z1278,Z4700,Z1278,Z1278⟩,⟨Z1968,(R (R Z5697 u63 63) u127 127),Z1968,Z1968⟩,⟨Z2748,Z6770,Z2748,Z2748⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z3741,(R (R Z7799 u44 44) u108 108),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨Z1410,(R (R Z4868 u72 72) u103 103),Z1410,Z1410⟩,⟨Z2153,Z5809,Z2153,Z2153⟩,⟨Z2867,(R (R Z6975 u44 44) u108 108),Z2867,Z2867⟩⟩,⟨⟨Z979,(R Z4034 u72 72),Z979,Z979⟩,⟨(R u29 Z1555 29),Z5298,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2332 45),Z6068,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3025 u63 63),Z7139,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3061,(R (R Z7208 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R u84 Z1032 84),Z4246,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u80 Z1649 80),Z5441,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u45 Z2397 45),Z6172,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3392,Z7489,(R u65 Z221 65)⟩,⟨Z1182,Z4556,Z1182,Z1182⟩,⟨Z1848,(R (R Z5586 u63 63) u127 127),Z1848,Z1848⟩,⟨(R u113 Z2603 113),Z6584,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3614,(R (R Z7668 u44 44) u108 108),(R u65 Z446 65)⟩,⟨Z1341,(R (R Z4731 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2033,(R (R (R Z5731 u63 63) u103 103) u127 127),Z2033,Z2033⟩,⟨Z2777,Z6834,Z2777,Z2777⟩⟩,⟨⟨(R u80 Z757 80),Z3810,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u84 Z1454 84),Z5212,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨Z2203,(R (R Z5849 u63 63) u127 127),Z2203,Z2203⟩,⟨(R u113 Z2928 113),Z7044,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u45 (R u29 Z3115 29) 45),(R (R Z7273 u44 44) u108 108),(R u1 Z42 1)⟩,⟨(R u93 Z1077 93),(R (R Z4367 u63 63) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1736,(R (R (R Z5487 u63 63) u103 103) u127 127),Z1736,Z1736⟩,⟨(R u113 Z2506 113),Z6272,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3463,Z7522,(R u78 Z281 78)⟩,⟨Z1204,Z4608,Z1204,Z1204⟩,⟨(R u45 Z1879 45),(R (R Z5624 u63 63) u127 127),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2654 u20 20),Z6668,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R u12 Z513 12),Z3656,(R (R Z7714 u44 44) u108 108),(R u12 Z513 12)⟩,⟨Z1362,(R (R (R Z4812 u63 63) u72 72) u127 127),Z1362,Z1362⟩,⟨Z2050,(R (R Z5752 u63 63) u127 127),Z2050,Z2050⟩,⟨(R Z2809 u63 63),(R (R Z6867 u44 44) u108 108),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z883,Z3874,Z883,Z883⟩,⟨(R u93 Z1486 93),Z5249,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2238 u108 108),Z5869,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2968,Z7086,Z2968,Z2968⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u64 Z3276 64),(R (R Z7325 u44 44) u108 108),(R u1 Z91 1)⟩,⟨Z1119,Z4450,Z1119,Z1119⟩,⟨Z1765,Z5523,Z1765,Z1765⟩,⟨(R u49 Z2523 49),Z6444,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z322,Z3527,Z7572,Z322⟩,⟨(R u84 Z1232 84),Z4658,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1950,Z5667,Z1950,Z1950⟩,⟨Z2675,Z6737,Z2675,Z2675⟩⟩,⟨⟨(R Z559 u76 76),Z3712,Z7759,(R Z559 u76 76)⟩,⟨Z1394,(R (R Z4851 u72 72) u103 103),Z1394,Z1394⟩,⟨(R u45 Z2090 45),(R (R Z5788 u63 63) u127 127),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u64 Z2849 64),(R (R Z6925 u44 44) u108 108),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z954,(R Z4010 u72 72),Z954,Z954⟩,⟨(R u93 Z1527 93),(R (R Z5276 u63 63) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2314 109),Z6008,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2993,Z7116,Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3328,Z7351,(R u65 Z129 65)⟩,⟨Z1146,(R (R Z4511 u63 63) u127 127),Z1146,Z1146⟩,⟨(R Z1817 u103 103),(R Z5561 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2556 113),Z6511,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z363,Z3566,(R (R Z7636 u44 44) u108 108),Z363⟩,⟨(R u93 Z1292 93),(R (R Z4706 u63 63) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1973,(R (R Z5704 u63 63) u127 127),Z1973,Z1973⟩,⟨Z2754,Z6777,Z2754,Z2754⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3760,Z7804,(R u45 (R u29 Z637 29) 45)⟩,⟨Z1414,(R (R Z4879 u72 72) u103 103),Z1414,Z1414⟩,⟨(R Z2159 u44 44),(R (R Z5816 u63 63) u127 127),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2876,Z6987,Z2876,Z2876⟩⟩,⟨⟨(R u84 Z1016 84),(R (R (R Z4046 u63 63) u72 72) u127 127),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u29 Z1567 29),Z5305,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2356 109),Z6088,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3034,Z7150,Z3034,Z3034⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u64 Z3070 64),Z7240,(R u65 Z29 65)⟩,⟨(R u84 Z1036 84),Z4314,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5453 u63 63) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6200,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3397,(R (R Z7494 u44 44) u108 108),(R u65 Z233 65)⟩,⟨Z1190,Z4577,Z1190,Z1190⟩,⟨Z1856,(R (R Z5597 u63 63) u127 127),Z1856,Z1856⟩,⟨(R u113 Z2613 113),(R (R Z6604 u44 44) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z459,Z3618,Z7689,Z459⟩,⟨Z1346,(R Z4772 u72 72),Z1346,Z1346⟩,⟨Z2037,(R (R Z5737 u63 63) u127 127),Z2037,Z2037⟩,⟨Z2781,Z6843,Z2781,Z2781⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z3823,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u29 Z1470 29),(R (R Z5221 u63 63) u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2212 u44 44),Z5853,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2942,Z7055,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u109 (R u93 Z3150 93) 109),Z7280,(R u65 Z62 65)⟩,⟨Z1091,Z4384,Z1091,Z1091⟩,⟨Z1751,Z5499,Z1751,Z1751⟩,⟨(R u113 Z2510 113),Z6288,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u78 Z291 78),Z3488,(R (R Z7532 u44 44) u108 108),(R u78 Z291 78)⟩,⟨Z1211,(R (R Z4620 u63 63) u127 127),Z1211,Z1211⟩,⟨(R u109 Z1917 109),Z5639,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2662,Z6696,Z2662,Z2662⟩⟩,⟨⟨(R u12 Z518 12),Z3675,Z7728,(R u12 Z518 12)⟩,⟨Z1374,(R Z4821 u72 72),Z1374,Z1374⟩,⟨Z2067,(R Z5763 u103 103),Z2067,Z2067⟩,⟨(R Z2835 u127 127),Z6887,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u84 Z920 84),Z3879,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1492 93),Z5255,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2297 45),Z5878,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2976,Z7095,Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u64 Z3280 64),(R (R Z7336 u44 44) u108 108),(R u1 Z101 1)⟩,⟨Z1128,Z4464,Z1128,Z1128⟩,⟨Z1783,Z5529,Z1783,Z1783⟩,⟨(R u49 Z2528 49),Z6456,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z340,Z3534,(R (R Z7590 u44 44) u108 108),Z340⟩,⟨(R u84 Z1240 84),Z4668,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1956,(R (R Z5679 u63 63) u127 127),Z1956,Z1956⟩,⟨(R u113 Z2713 113),Z6745,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z563 u76 76),Z3718,Z7772,(R Z563 u76 76)⟩,⟨Z1401,(R Z4856 u72 72),Z1401,Z1401⟩,⟨(R u109 Z2115 109),(R (R (R Z5795 u63 63) u103 103) u127 127),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2853,Z6947,Z2853,Z2853⟩⟩,⟨⟨(R Z960 u20 20),(R Z4016 u72 72),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1531 93),(R Z5286 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2319 109),Z6032,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2997,Z7122,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3339,(R (R Z7363 u44 44) u108 108),(R u12 Z146 12)⟩,⟨Z1151,Z4526,Z1151,Z1151⟩,⟨Z1822,(R (R (R Z5565 u63 63) u103 103) u127 127),Z1822,Z1822⟩,⟨Z2575,Z6528,Z2575,Z2575⟩⟩,⟨⟨Z372,Z3572,Z7643,Z372⟩,⟨Z1307,Z4710,Z1307,Z1307⟩,⟨Z1983,Z5712,Z1983,Z1983⟩,⟨Z2762,Z6818,Z2762,Z2762⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z3764,(R (R Z7820 u44 44) u108 108),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u12 Z1423 12),(R Z4887 u72 72),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨Z2171,(R Z5825 u103 103),Z2171,Z2171⟩,⟨Z2885,(R (R Z7002 u44 44) u108 108),Z2885,Z2885⟩⟩,⟨⟨(R u84 Z1020 84),Z4198,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u93 Z1590 93),(R (R Z5309 u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2360 109),Z6120,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3046 u127 127),(R (R Z7156 u44 44) u108 108),(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z3051 u127 127),Z7180,(R u1 Z18 1)⟩,⟨(R u84 Z1025 84),Z4219,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u64 Z1613 64),Z5420,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6132,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩⟩,⟨⟨(R Z164 u20 20),Z3361,(R (R Z7377 u44 44) u108 108),(R Z164 u20 20)⟩,⟨Z1167,Z4542,Z1167,Z1167⟩,⟨Z1831,Z5579,Z1831,Z1831⟩,⟨(R u49 Z2586 49),Z6552,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z379 u16 16),Z3589,(R (R Z7653 u44 44) u108 108),(R Z379 u16 16)⟩,⟨Z1327,(R (R Z4720 u63 63) u127 127),Z1327,Z1327⟩,⟨Z1999,Z5720,Z1999,Z1999⟩,⟨Z2770,Z6824,Z2770,Z2770⟩⟩,⟨⟨(R Z745 u16 16),Z3793,(R (R Z7828 u44 44) u108 108),(R Z745 u16 16)⟩,⟨(R u84 Z1441 84),(R (R (R Z4897 u63 63) u72 72) u127 127),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2182,(R Z5835 u103 103),Z2182,Z2182⟩,⟨(R Z2891 u128 128),(R (R Z7017 u44 44) u108 108),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z3099 u108 108) u128 128),Z7249,Z35⟩,⟨(R u84 Z1041 84),Z4350,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5463 u63 63) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u80 Z2476 80),Z6247,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨Z251,Z3433,Z7506,Z251⟩,⟨Z1196,(R (R Z4588 u63 63) u127 127),Z1196,Z1196⟩,⟨(R Z1866 u108 108),Z5605,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2626,(R (R Z6632 u44 44) u108 108),Z2626,Z2626⟩⟩,⟨⟨(R u78 Z492 78),Z3635,Z7703,(R u78 Z492 78)⟩,⟨Z1353,(R Z4782 u72 72),Z1353,Z1353⟩,⟨Z2043,Z5745,Z2043,Z2043⟩,⟨Z2786,Z6858,Z2786,Z2786⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3854,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1476 29),Z5231,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2231,(R (R Z5862 u63 63) u127 127),Z2231,Z2231⟩,⟨Z2956,(R (R Z7061 u44 44) u108 108),Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3202,Z7309,(R u65 Z68 65)⟩,⟨Z1107,Z4412,Z1107,Z1107⟩,⟨Z1756,(R (R Z5505 u63 63) u127 127),Z1756,Z1756⟩,⟨(R u113 Z2515 113),Z6416,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z302,Z3496,(R (R Z7546 u44 44) u108 108),Z302⟩,⟨(R Z1223 u20 20),(R Z4638 u103 103),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z1937,(R (R Z5649 u63 63) u127 127),Z1937,Z1937⟩,⟨(R u84 Z2667 84),Z6720,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z550,Z3684,Z7743,Z550⟩,⟨Z1383,(R Z4827 u72 72),Z1383,Z1383⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R Z5773 u63 63) u127 127),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2841,Z6897,Z2841,Z2841⟩⟩,⟨⟨(R u84 Z925 84),(R Z3983 u72 72),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u29 Z1501 29),Z5266,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2303 45),Z5956,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2985,Z7107,Z2985,Z2985⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u64 (R Z3289 u63 63) 64),Z7343,(R u65 Z116 65)⟩,⟨Z1139,Z4476,Z1139,Z1139⟩,⟨Z1800,Z5539,Z1800,Z1800⟩,⟨(R u113 Z2549 113),Z6476,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3543,(R (R Z7612 u44 44) u108 108),(R (R Z350 u72 72) u103 103)⟩,⟨(R u29 Z1255 29),Z4695,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1963,(R (R Z5692 u63 63) u127 127),Z1963,Z1963⟩,⟨Z2734,(R (R Z6757 u44 44) u108 108),Z2734,Z2734⟩⟩,⟨⟨(R u12 Z579 12),Z3735,(R (R Z7780 u44 44) u108 108),(R u12 Z579 12)⟩,⟨Z1407,(R Z4864 u72 72),Z1407,Z1407⟩,⟨Z2133,(R (R Z5806 u63 63) u127 127),Z2133,Z2133⟩,⟨(R u64 Z2858 64),(R (R Z6964 u44 44) u108 108),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u84 Z970 84),(R Z4027 u72 72),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R (R (R Z5291 u63 63) u103 103) u127 127),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6059,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3009,Z7133,Z3009,Z3009⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3056,Z7185,(R u65 Z22 65)⟩,⟨(R u84 Z1029 84),Z4240,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u80 Z1638 80),(R (R Z5430 u63 63) u127 127),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u45 Z2386 45),Z6156,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z194,Z3375,(R (R Z7381 u44 44) u108 108),Z194⟩,⟨Z1177,(R (R Z4551 u63 63) u127 127),Z1177,Z1177⟩,⟨(R Z1844 u44 44),(R (R Z5583 u63 63) u127 127),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u49 Z2590 49),Z6572,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3595,Z7662,(R u65 Z434 65)⟩,⟨Z1333,(R (R Z4727 u63 63) u127 127),Z1333,Z1333⟩,⟨Z2030,(R Z5727 u103 103),Z2030,Z2030⟩,⟨Z2774,Z6831,Z2774,Z2774⟩⟩,⟨⟨Z750,Z3799,Z750,Z750⟩,⟨(R u84 Z1448 84),Z5208,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R Z2186 u108 108),(R (R Z5846 u63 63) u127 127),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2916,Z7027,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3103 u108 108) u128 128),(R (R Z7258 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R u29 Z1051 29),Z4360,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1729,(R (R Z5480 u63 63) u127 127),Z1729,Z1729⟩,⟨(R u49 Z2497 49),Z6260,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z268 u14 14),Z3439,Z7513,(R Z268 u14 14)⟩,⟨Z1200,Z4595,Z1200,Z1200⟩,⟨(R Z1870 u108 108),Z5612,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2651 u20 20),(R (R Z6648 u44 44) u108 108),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u78 Z504 78),Z3645,Z7710,(R u78 Z504 78)⟩,⟨Z1357,(R Z4803 u72 72),Z1357,Z1357⟩,⟨Z2047,(R (R Z5749 u63 63) u127 127),Z2047,Z2047⟩,⟨Z2797,(R (R Z6864 u44 44) u108 108),Z2797,Z2797⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3866,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1483 29),Z5235,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2235,Z5866,Z2235,Z2235⟩,⟨Z2963,Z7082,Z2963,Z2963⟩⟩⟩,⟨⟨⟨Z88,(R Z3208 u128 128),Z7320,Z88⟩,⟨Z1116,Z4422,Z1116,Z1116⟩,⟨Z1761,Z5519,Z1761,Z1761⟩,⟨(R u113 Z2519 113),Z6432,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z310,Z3503,Z7568,Z310⟩,⟨(R u84 Z1228 84),(R (R (R Z4647 u63 63) u103 103) u127 127),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1947,Z5660,Z1947,Z1947⟩,⟨(R u84 Z2672 84),Z6734,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨Z556,Z3697,(R (R Z7751 u44 44) u108 108),Z556⟩,⟨Z1391,(R Z4846 u72 72),Z1391,Z1391⟩,⟨Z2083,(R (R Z5782 u63 63) u127 127),Z2083,Z2083⟩,⟨Z2846,Z6920,Z2846,Z2846⟩⟩,⟨⟨Z934,(R Z3994 u72 72),Z934,Z934⟩,⟨(R u29 Z1507 29),Z5272,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2309 45),Z5992,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2989,Z7112,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3320,Z7347,(R u65 Z126 65)⟩,⟨Z1143,Z4502,Z1143,Z1143⟩,⟨(R Z1813 u103 103),Z5554,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2553 113),Z6496,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z357,Z3561,Z7633,Z357⟩,⟨(R u93 Z1281 93),Z4703,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1969,Z5699,Z1969,Z1969⟩,⟨Z2749,Z6771,Z2749,Z2749⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z3756,(R (R Z7800 u44 44) u108 108),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨Z1411,(R Z4872 u72 72),Z1411,Z1411⟩,⟨Z2156,(R (R Z5810 u63 63) u127 127),Z2156,Z2156⟩,⟨Z2869,Z6976,Z2869,Z2869⟩⟩,⟨⟨Z980,(R Z4036 u72 72),Z980,Z980⟩,⟨(R u29 Z1556 29),Z5299,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2334 45),Z6072,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3028,(R (R Z7145 u44 44) u108 108),Z3028,Z3028⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u64 Z3063 64),Z7230,(R u65 Z26 65)⟩,⟨(R u84 Z1033 84),(R (R Z4250 u63 63) u127 127),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R Z1654 u128 128),(R (R Z5442 u63 63) u127 127),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u109 Z2409 109),Z6184,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3393,Z7490,(R u65 Z226 65)⟩,⟨Z1183,(R Z4559 u103 103),Z1183,Z1183⟩,⟨Z1850,Z5587,Z1850,Z1850⟩,⟨(R u113 Z2604 113),Z6588,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3615,(R (R Z7669 u44 44) u108 108),(R u65 Z447 65)⟩,⟨Z1342,(R (R Z4732 u63 63) u127 127),Z1342,Z1342⟩,⟨Z2034,Z5734,Z2034,Z2034⟩,⟨Z2778,Z6837,Z2778,Z2778⟩⟩,⟨⟨(R u80 Z758 80),Z3813,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u84 Z1457 84),(R Z5214 u103 103),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨Z2209,Z5850,Z2209,Z2209⟩,⟨(R u113 Z2933 113),Z7045,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u45 (R u29 Z3124 29) 45),(R (R Z7274 u44 44) u108 108),(R u1 Z43 1)⟩,⟨(R u93 Z1082 93),(R (R Z4368 u63 63) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1737,(R (R Z5493 u63 63) u127 127),Z1737,Z1737⟩,⟨(R u113 Z2507 113),Z6276,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u78 Z282 78),Z3464,(R (R Z7524 u44 44) u108 108),(R u78 Z282 78)⟩,⟨Z1205,Z4612,Z1205,Z1205⟩,⟨(R u45 Z1880 45),(R Z5627 u103 103),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2659,Z6676,Z2659,Z2659⟩⟩,⟨⟨(R u12 Z515 12),Z3671,(R (R Z7715 u44 44) u108 108),(R u12 Z515 12)⟩,⟨Z1368,(R Z4814 u72 72),Z1368,Z1368⟩,⟨Z2051,(R Z5753 u103 103),Z2051,Z2051⟩,⟨Z2817,Z6869,Z2817,Z2817⟩⟩,⟨⟨Z901,Z3875,Z901,Z901⟩,⟨(R u93 Z1488 93),(R Z5250 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2239 u108 108),(R (R Z5870 u63 63) u127 127),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2970,(R (R Z7088 u44 44) u108 108),Z2970,Z2970⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u64 Z3277 64),Z7332,(R u1 Z92 1)⟩,⟨Z1121,Z4454,Z1121,Z1121⟩,⟨Z1770,(R Z5524 u103 103),Z1770,Z1770⟩,⟨(R u49 Z2524 49),Z6449,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z323,Z3528,Z7576,Z323⟩,⟨(R u84 Z1234 84),Z4659,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1951,(R (R Z5671 u63 63) u127 127),Z1951,Z1951⟩,⟨(R u49 Z2682 49),Z6738,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z560 u76 76),Z3713,(R (R Z7769 u44 44) u108 108),(R Z560 u76 76)⟩,⟨Z1395,(R Z4852 u72 72),Z1395,Z1395⟩,⟨(R u45 Z2096 45),(R Z5790 u103 103),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2850,Z6926,Z2850,Z2850⟩⟩,⟨⟨(R Z957 u20 20),(R Z4012 u72 72),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1528 93),Z5280,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2315 109),Z6012,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2994,Z7119,Z2994,Z2994⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3333,Z7354,(R u65 Z130 65)⟩,⟨Z1147,(R (R Z4512 u63 63) u127 127),Z1147,Z1147⟩,⟨Z1818,(R Z5562 u103 103),Z1818,Z1818⟩,⟨(R u113 Z2557 113),Z6512,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z365,Z3568,Z7637,Z365⟩,⟨(R u93 Z1293 93),(R (R Z4707 u63 63) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1974,(R (R Z5706 u63 63) u127 127),Z1974,Z1974⟩,⟨Z2755,(R (R Z6799 u44 44) u108 108),Z2755,Z2755⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z3761,Z7808,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u12 Z1416 12),(R (R Z4880 u72 72) u103 103),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R Z2160 u44 44),(R (R (R Z5822 u63 63) u103 103) u127 127),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2878,Z6990,Z2878,Z2878⟩⟩,⟨⟨(R u84 Z1017 84),(R (R (R Z4047 u63 63) u72 72) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u93 Z1580 93),(R (R Z5306 u63 63) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2357 109),Z6092,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3035,(R (R Z7152 u44 44) u108 108),Z3035,Z3035⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3080,(R (R Z7241 u44 44) u108 108),(R u65 Z30 65)⟩,⟨(R u84 Z1037 84),Z4326,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5457,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2435,(R (R Z6208 u44 44) u108 108),Z2435,Z2435⟩⟩,⟨⟨(R u65 Z239 65),Z3399,Z7501,(R u65 Z239 65)⟩,⟨Z1191,Z4578,Z1191,Z1191⟩,⟨Z1857,(R Z5600 u103 103),Z1857,Z1857⟩,⟨(R u113 Z2614 113),Z6612,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u12 Z462 12),Z3619,(R (R Z7690 u44 44) u108 108),(R u12 Z462 12)⟩,⟨Z1347,(R Z4773 u72 72),Z1347,Z1347⟩,⟨Z2038,Z5741,Z2038,Z2038⟩,⟨Z2782,Z6848,Z2782,Z2782⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z3830,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u29 Z1471 29),Z5224,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2213 u44 44),Z5854,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z2946,Z7056,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u109 (R u93 Z3151 93) 109),Z7281,(R u65 Z63 65)⟩,⟨Z1095,(R Z4390 u103 103),Z1095,Z1095⟩,⟨Z1752,Z5501,Z1752,Z1752⟩,⟨(R u113 Z2511 113),Z6384,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z292,Z3489,Z7533,Z292⟩,⟨Z1215,(R Z4622 u103 103),Z1215,Z1215⟩,⟨(R Z1920 u103 103),(R (R Z5642 u63 63) u127 127),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u84 Z2663 84),Z6704,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R u12 Z519 12),Z3677,Z7733,(R u12 Z519 12)⟩,⟨Z1375,(R Z4822 u72 72),Z1375,Z1375⟩,⟨Z2068,(R Z5764 u103 103),Z2068,Z2068⟩,⟨(R (R Z2837 u103 103) u127 127),Z6888,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u84 Z921 84),Z3881,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1493 93),(R (R Z5257 u63 63) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2298 45),Z5886,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2978,Z7096,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u64 Z3281 64),Z7337,(R u1 Z102 1)⟩,⟨Z1131,(R (R Z4466 u63 63) u127 127),Z1131,Z1131⟩,⟨Z1788,(R (R Z5531 u63 63) u127 127),Z1788,Z1788⟩,⟨(R u49 Z2529 49),Z6460,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z343,Z3536,Z7592,Z343⟩,⟨Z1242,(R (R Z4670 u63 63) u127 127),Z1242,Z1242⟩,⟨Z1957,(R Z5681 u103 103),Z1957,Z1957⟩,⟨(R u113 Z2714 113),Z6746,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z564,Z3719,(R (R Z7776 u44 44) u108 108),Z564⟩,⟨Z1402,(R (R (R Z4858 u63 63) u72 72) u127 127),Z1402,Z1402⟩,⟨(R u109 Z2116 109),Z5797,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u64 Z2854 64),Z6948,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z962,(R (R Z4018 u72 72) u103 103),Z962,Z962⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5287 u103 103),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u109 Z2320 109),Z6040,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2998,Z7123,Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3351,(R (R Z7370 u44 44) u108 108),(R u12 Z150 12)⟩,⟨Z1154,Z4534,Z1154,Z1154⟩,⟨Z1824,(R (R Z5571 u63 63) u127 127),Z1824,Z1824⟩,⟨(R u49 Z2576 49),Z6536,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z374 u16 16),Z3574,(R (R Z7645 u44 44) u108 108),(R Z374 u16 16)⟩,⟨Z1309,Z4712,Z1309,Z1309⟩,⟨Z1984,Z5714,Z1984,Z1984⟩,⟨Z2763,Z6820,Z2763,Z2763⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z3765,(R (R Z7821 u44 44) u108 108),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u12 Z1425 12),(R (R (R Z4888 u63 63) u72 72) u127 127),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2172,(R (R (R Z5827 u63 63) u103 103) u127 127),Z2172,Z2172⟩,⟨(R Z2887 u128 128),(R (R Z7009 u44 44) u108 108),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u84 Z1021 84),Z4202,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u93 Z1591 93),Z5310,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2361 109),Z6123,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3047 u127 127),Z7158,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38101 ok38101)
