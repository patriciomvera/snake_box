import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s23395 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139649654702126) (lf 57349) (lf 57349)) (node (lf 6936768500368374268044) (lf 972874286937866288) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306960629957) (lf 7969786163542802956324) (lf 130306960629957) (lf 130306960629957)) (lf 62129856946257)) (node (node (lf 11476770955) (lf 138549069316126) (lf 11476770955) (lf 11476770955)) (node (lf 134702591025331) (lf 6493884492663606050824) (lf 134702591025331) (lf 134702591025331)) (node (lf 103367511432038939215151126) (lf 8707691961886615994416) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1144050110474928310)) (node (node (lf 10182981059645553156114) (lf 1130480481410842632) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 2056383) (lf 9076680864566774104072) (lf 2056383) (lf 2056383)) (node (lf 14832803997) (lf 9076861061328427384936) (lf 14832803997) (lf 14832803997)) (lf 3490079)) (node (node (lf 98967590576260) (lf 1130537656418992142) (lf 98967590576260) (lf 98967590576260)) (node (lf 1026937276696404100) (lf 747675608838094862) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 7449927751) (lf 3195245))) (node (node (node (lf 4630814725) (lf 138551351017536) (lf 4630814725) (lf 4630814725)) (node (lf 97318524477583) (lf 138001057972280) (lf 97318524477583) (lf 97318524477583)) (node (lf 6510223437) (lf 7969885242734605287460) (lf 6510223437) (lf 6510223437)) (lf 132507057856689)) (node (node (lf 95118293049477) (lf 9371900848231422787630) (lf 95118293049477) (lf 95118293049477)) (node (lf 31339772698647) (lf 7231799291609604079624) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777753) (lf 9076770958549554233392) (lf 1777753) (lf 1777753)) (lf 9335178535360133824700)) (node (node (lf 10256777044238822162438) (lf 85221278613512) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8389107741) (lf 9076861008551869251592) (lf 8389107741) (lf 8389107741)) (lf 17114603743) (lf 3391803)) (node (node (lf 2617548809) (lf 85222218383382) (lf 2617548809) (lf 2617548809)) (node (lf 48933166964805) (lf 882783597659455502) (lf 48933166964805) (lf 48933166964805)) (lf 132506789404873) (lf 3252619))) (node (node (node (lf 1543626759) (lf 1753174) (lf 1543626759) (lf 1543626759)) (node (lf 4362477615) (lf 1130522267014070342) (lf 4362477615) (lf 4362477615)) (node (lf 14430134419) (lf 9076843009546522525732) (lf 14430134419) (lf 14430134419)) (lf 68727329169461)) (node (node (lf 96217938911367) (lf 112163071557696) (lf 96217938911367) (lf 96217938911367)) (node (lf 135802505322663) (lf 6494001586253917896712) (lf 135802505322663) (lf 135802505322663)) (node (lf 104576584825608356753915930) (lf 101162452385848) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 8389402689)) (node (node (lf 1286299) (lf 747682759690207244) (lf 1286299) (lf 1286299)) (node (lf 8523341871) (lf 6789194529629104635916) (lf 8523341871) (lf 8523341871)) (lf 1925349) (lf 3342663)) (node (node (lf 7046832137) (lf 1130531060825522212) (lf 7046832137) (lf 7046832137)) (node (lf 48933703852041) (lf 8560036930209727168534) (lf 48933703852041) (lf 48933703852041)) (lf 68726792233005) (lf 105563585773596))) (node (node (node (lf 7305658333200028598407) (lf 7822338307344378200092) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3691421747) (lf 138005219033168) (lf 3691421747) (lf 3691421747)) (node (lf 134704470204565) (lf 7305793449980110340134) (lf 134704470204565) (lf 134704470204565)) (lf 13798732086116386390102)) (node (node (lf 5436219401) (lf 131955086458956) (lf 5436219401) (lf 5436219401)) (node (lf 12416630964) (lf 792708308590264328) (lf 12416630964) (lf 12416630964)) (node (lf 6510321749) (lf 972886377069412422) (lf 6510321749) (lf 6510321749)) (lf 3195157)) (node (node (lf 14966579351) (lf 738675560569667598) (lf 14966579351) (lf 14966579351)) (node (lf 106115557171377) (lf 675618014800035854) (lf 106115557171377) (lf 106115557171377)) (lf 15906709733) (lf 3293529)) (node (node (lf 90673421238059478307651620) (lf 1130522264866586662) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8560262138234951729288) (lf 1044917583902015510) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 132507057627309) (lf 98967589650476)))) (node (node (node (node (lf 1138821) (lf 105565330604086) (lf 1138821) (lf 1138821)) (node (lf 8707709974640019669132) (lf 1130531061630828592) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062970472097464516) (lf 9002803831672416895012) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 62129856913457)) (node (node (lf 13624500363) (lf 8855301941074556616748) (lf 13624500363) (lf 13624500363)) (node (lf 101716973625493) (lf 8559919828922833928200) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110881943) (lf 882802289357127728) (lf 122610110881943) (lf 122610110881943)) (lf 2072827)) (node (node (lf 99516339626117) (lf 738675560167014408) (lf 99516339626117) (lf 99516339626117)) (node (lf 1400987) (lf 9002902895471056437256) (lf 1400987) (lf 1400987)) (lf 1826911) (lf 3309863)) (node (node (lf 1026919682631049348) (lf 828747553519894548) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12027736550504451858438) (lf 792711605111881742) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 6912794663) (lf 3211631))) (node (node (node (lf 13221568645) (lf 1638472) (lf 13221568645) (lf 13221568645)) (node (lf 7010555477762724118670) (lf 1130531062167699512) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7584096337) (lf 9002902910864219226148) (lf 7584096337) (lf 7584096337)) (lf 16175169712)) (node (node (lf 774704907278172292) (lf 105565196386356) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 65424633159703) (lf 8559964864919107715080) (lf 65424633159703) (lf 65424633159703)) (node (lf 1549287205854937160) (lf 1107982273276133424) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 140204511772862)) (node (node (lf 118209782145171) (lf 1044920334828765192) (lf 118209782145171) (lf 118209782145171)) (node (lf 16980123837) (lf 6493893502061884063756) (lf 16980123837) (lf 16980123837)) (lf 17114587295) (lf 3408193)) (node (node (lf 7046832167) (lf 1130500274499485732) (lf 7046832167) (lf 7046832167)) (node (lf 57729796874311) (lf 6493992585651732906004) (lf 57729796874311) (lf 57729796874311)) (lf 128108541542600) (lf 3187075))) (node (node (node (lf 4764917767) (lf 1835104) (lf 4764917767) (lf 4764917767)) (node (lf 7583703085) (lf 1130533262130511942) (lf 7583703085) (lf 7583703085)) (node (lf 48933972369477) (lf 7305703377987562766374) (lf 48933972369477) (lf 48933972369477)) (lf 139104664576181)) (node (node (lf 95668115988618) (lf 9371909865326282195008) (lf 95668115988618) (lf 95668115988618)) (node (lf 9076653869361651925158) (lf 7969741112153366380552) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056413) (lf 9076770962947600744504) (lf 2056413) (lf 2056413)) (lf 3162371)) (node (node (lf 1286173) (lf 828747552983023628) (lf 1286173) (lf 1286173)) (node (lf 12953575583) (lf 7231952416195958210572) (lf 12953575583) (lf 12953575583)) (lf 1990891) (lf 3490125)) (node (node (lf 11745468587) (lf 1107975678689460260) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147973) (lf 7969786155846221561878) (lf 128106595147973) (lf 128106595147973)) (lf 110016824881924623227781164) (lf 1277980))) (node (node (node (lf 598025) (lf 138548935098396) (lf 598025) (lf 598025)) (node (lf 12282388627) (lf 127553751597160) (lf 12282388627) (lf 12282388627)) (node (lf 9002984002601856041108) (lf 891803993067012134) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 13798732086115580952630)) (node (node (lf 1225023082331226120) (lf 131955623329876) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 499739) (lf 7969822176946659196936) (lf 499739) (lf 499739)) (node (lf 6241820749) (lf 8560262136579375169606) (lf 6241820749) (lf 6241820749)) (lf 3277079)) (node (node (lf 15100797085) (lf 792718756098211854) (lf 15100797085) (lf 15100797085)) (node (lf 869299194305118384) (lf 6789140487533087719438) (lf 869299194305118384) (lf 869299194305118384)) (lf 16443613413) (lf 3539291)) (node (node (lf 97318390292621) (lf 91269867880486) (lf 97318390292621) (lf 97318390292621)) (node (lf 15772262603) (lf 6789149506826970382372) (lf 15772262603) (lf 15772262603)) (lf 139104127393965) (lf 117659287601196)))) (node (node (node (node (lf 1204363) (lf 138550679928886) (lf 1204363) (lf 1204363)) (node (lf 61026184060967) (lf 138000521347120) (lf 61026184060967) (lf 61026184060967)) (node (lf 8707854107422429315212) (lf 7969822192339821985828) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7584194665)) (node (node (lf 42333143932939) (lf 131952938975276) (lf 42333143932939) (lf 42333143932939)) (node (lf 6936804533563976614036) (lf 6493893499862860808200) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 118211661586583) (lf 8560181059691454447664) (lf 118211661586583) (lf 118211661586583)) (lf 2072701)) (node (node (lf 954862087519248530) (lf 792718755695558664) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4362575917) (lf 1062924286098538504) (lf 4362575917) (lf 4362575917)) (lf 6510338079) (lf 3457325)) (node (node (lf 127005875364007) (lf 137998642298900) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023044231) (lf 7305739393590442262542) (lf 127008023044231) (lf 127008023044231)) (lf 16577781959) (lf 3342703))) (node (node (node (lf 11074183301) (lf 1671244) (lf 11074183301) (lf 11074183301)) (node (lf 855780697969049742) (lf 1130537659237564472) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6510223437) (lf 90167336108068) (lf 6510223437) (lf 6510223437)) (lf 7986913395)) (node (node (lf 918828892453707908) (lf 138550545711156) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 105015777091751) (lf 7231862342004387381256) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441764553) (lf 891813886658396216) (lf 119311441764553) (lf 119311441764553)) (lf 8523849841)) (node (node (lf 118209782145159) (lf 137997836992520) (lf 118209782145159) (lf 118209782145159)) (node (lf 12684992669) (lf 8559928838321111941132) (lf 12684992669) (lf 12684992669)) (lf 15101321433) (lf 3227973)) (node (node (lf 3825606693) (lf 891802896575283236) (lf 3825606693) (lf 3825606693)) (node (lf 57729259986953) (lf 738671710131486740) (lf 57729259986953) (lf 57729259986953)) (lf 7449976939) (lf 3539325))) (node (node (node (lf 11208302727) (lf 138554572243056) (lf 11208302727) (lf 11208302727)) (node (lf 132503030849709) (lf 1130538759688732742) (lf 132503030849709) (lf 132503030849709)) (node (lf 64327135043605) (lf 8707655927592038826022) (lf 64327135043605) (lf 64327135043605)) (lf 1135041812513980596)) (node (node (lf 3288457229) (lf 112163608428616) (lf 3288457229) (lf 3288457229)) (node (lf 9076653868811560468630) (lf 9002758780282980319240) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056415) (lf 891820483728162884) (lf 2056415) (lf 2056415)) (lf 3318163)) (node (node (lf 12684861589) (lf 137998105182220) (lf 12684861589) (lf 12684861589)) (node (lf 17114325175) (lf 828739304632549388) (lf 17114325175) (lf 17114325175)) (lf 7852597349) (lf 3539279)) (node (node (lf 15772016811) (lf 1130504672680280102) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147913) (lf 828744800177422358) (lf 128106595147913) (lf 128106595147913)) (lf 139104127639757) (lf 95668115193886))) (node (node (node (lf 109960357789828) (lf 8855220868584682405918) (lf 109960357789828) (lf 109960357789828)) (node (lf 1482805) (lf 1130537662727225452) (lf 1482805) (lf 1482805)) (node (lf 48934106587207) (lf 8707908129171172032550) (lf 48934106587207) (lf 48934106587207)) (lf 140204310323415)) (node (node (lf 10134659219) (lf 139652339056726) (lf 10134659219) (lf 10134659219)) (node (lf 1564861) (lf 9002839845076273135624) (lf 1564861) (lf 1564861)) (node (lf 6241755165) (lf 1108004263508508752) (lf 6241755165) (lf 6241755165)) (lf 3440925)) (node (node (lf 15033680028) (lf 1130512367651176462) (lf 15033680028) (lf 15033680028)) (node (lf 11953940561512800755716) (lf 7969732108252646506510) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 16443547813) (lf 3514795)) (node (node (lf 130303739125901) (lf 828759098861748272) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928820162629) (lf 8560036937906308562980) (lf 59928820162629) (lf 59928820162629)) (lf 9298226494919463764140) (lf 139649520484396)))) (node (node (node (node (lf 4630585349) (lf 116561118134336) (lf 4630585349) (lf 4630585349)) (node (lf 91277957943850287122169870) (lf 882806692436803640) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7449747471) (lf 7305793448880598712356) (lf 7449747471) (lf 7449747471)) (lf 62129722499121)) (node (node (lf 42334217805837) (lf 8265006131814288850990) (lf 42334217805837) (lf 42334217805837)) (node (lf 9002857884217955877012) (lf 639585919246123016) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571222) (lf 1062946276331094064) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1139548161054703836)) (node (node (lf 47832446984211) (lf 882790748243132424) (lf 47832446984211) (lf 47832446984211)) (node (lf 4094074909) (lf 8707908112678497615880) (lf 4094074909) (lf 4094074909)) (lf 1040479) (lf 3522863)) (node (node (lf 126455515504774) (lf 792718756635082774) (lf 126455515504774) (lf 126455515504774)) (node (lf 1035945575462789254) (lf 828740404144177166) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 1908841) (lf 3309941))) (node (node (node (lf 1105927) (lf 123159530176596) (lf 1105927) (lf 1105927)) (node (lf 35737416622125) (lf 1130531062973005892) (lf 35737416622125) (lf 35737416622125)) (node (lf 5839167571) (lf 972867686848200740) (lf 5839167571) (lf 5839167571)) (lf 16577880275)) (node (node (lf 25840603750411) (lf 117659958689846) (lf 25840603750411) (lf 25840603750411)) (node (lf 135802102669479) (lf 8560027915313891016712) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311374647496) (lf 891813888671662136) (lf 119311374647496) (lf 119311374647496)) (lf 8523751489)) (node (node (lf 963870385950048390) (lf 698136016963354636) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8523358271) (lf 7231862344203410636812) (lf 8523358271) (lf 8523358271)) (lf 942181) (lf 3211591)) (node (node (lf 7046897701) (lf 90168208523300) (lf 7046897701) (lf 7046897701)) (node (lf 57730333745221) (lf 6789140491931134230550) (lf 57730333745221) (lf 57730333745221)) (lf 1126029664986939562) (lf 94568469331996))) (node (node (node (lf 13355835527) (lf 139654889193596) (lf 13355835527) (lf 13355835527)) (node (lf 131953275027628) (lf 129752774836304) (lf 131953275027628) (lf 131953275027628)) (node (lf 134705007239381) (lf 7969822193439333613606) (lf 134705007239381) (lf 134705007239381)) (lf 2023543)) (node (node (lf 5436219407) (lf 138551887888456) (lf 5436219407) (lf 5436219407)) (node (lf 4362543159) (lf 792708306576998408) (lf 4362543159) (lf 4362543159)) (node (lf 1728667) (lf 972885277557784644) (lf 1728667) (lf 1728667)) (lf 3547567)) (node (node (lf 1302559) (lf 1130533258238197772) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 6789068429939049660430) (lf 1581121) (lf 1581121)) (lf 7315693605) (lf 3178841)) (node (node (lf 59926672416805) (lf 1130512369261789222) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107668906121) (lf 828744802190688278) (lf 128107668906121) (lf 128107668906121)) (lf 132507057823949) (lf 1294366))) (node (node (node (lf 1006739467) (lf 98966650126366) (lf 1006739467) (lf 1006739467)) (node (lf 64324987297813) (lf 138005219033198) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106488855) (lf 7231952435987167510576) (lf 48934106488855) (lf 48934106488855)) (lf 1144050111280365782)) (node (node (lf 1220629) (lf 138554572243056) (lf 1220629) (lf 1220629)) (node (lf 2056381) (lf 7969876220142187741192) (lf 2056381) (lf 2056381)) (node (lf 16980386013) (lf 129749754937424) (lf 16980386013) (lf 16980386013)) (lf 3359007)) (node (node (lf 3557138469) (lf 1130531059349127182) (lf 3557138469) (lf 3557138469)) (node (lf 112713432342661) (lf 9076536752677232869390) (lf 112713432342661) (lf 112713432342661)) (lf 7986815079) (lf 3178857)) (node (node (lf 130304812916909) (lf 891809493645049904) (lf 130304812916909) (lf 130304812916909)) (node (lf 100344827939109294114947084) (lf 6789194542823244169252) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 8523735087) (lf 112161863598126))))) (node (node (node (node (node (lf 155653) (lf 109963242962996) (lf 155653) (lf 155653)) (node (lf 8707709976289488486564) (lf 972874284790382640) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121509793800333) (lf 8560081973902582349860) (lf 121509793800333) (lf 121509793800333)) (lf 62129856946225)) (node (node (lf 13624254603) (lf 7084333445201925619756) (lf 13624254603) (lf 13624254603)) (node (lf 103916265447589) (lf 6789032397843495747592) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441748167) (lf 828759095841849392) (lf 119311441748167) (lf 119311441748167)) (lf 9372058511608756486326)) (node (node (lf 10182981059645083369476) (lf 698136016694919176) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1466539) (lf 891787498379329544) (lf 1466539) (lf 1466539)) (node (lf 16980353229) (lf 1108015258624966764) (lf 16980353229) (lf 16980353229)) (lf 3522847)) (node (node (lf 125356406571173) (lf 1130493676355878932) (lf 125356406571173) (lf 125356406571173)) (node (lf 1026937276964839556) (lf 8560036925811680657422) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 7449927719) (lf 3244397))) (node (node (node (lf 9463472261) (lf 139650862661696) (lf 9463472261) (lf 9463472261)) (node (lf 105015240155279) (lf 972878684984377400) (lf 105015240155279) (lf 105015240155279)) (node (lf 7583965261) (lf 8560181053094384680996) (lf 7583965261) (lf 7583965261)) (lf 16175169768)) (node (node (lf 112710479093893) (lf 131953073193006) (lf 112710479093893) (lf 112710479093893)) (node (lf 65424767508503) (lf 7305586267904576503816) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332287348821) (lf 8707908134668730171440) (lf 53332287348821) (lf 53332287348821)) (lf 2089087)) (node (node (lf 10256777044239291965446) (lf 137997836746760) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12953559221) (lf 5534662810227242549260) (lf 12953559221) (lf 12953559221)) (lf 15101321375) (lf 3522875)) (node (node (lf 7046750245) (lf 747687708499165220) (lf 7046750245) (lf 7046750245)) (node (lf 57729259987013) (lf 891790796914212878) (lf 57729259987013) (lf 57729259987013)) (lf 132506789388489) (lf 3309943))) (node (node (node (lf 2617368583) (lf 138552827412566) (lf 2617368583) (lf 2617368583)) (node (lf 401453) (lf 1044943975603830854) (lf 401453) (lf 401453)) (node (lf 16309182611) (lf 9076861023945032040484) (lf 16309182611) (lf 16309182611)) (lf 13724936101522781798484)) (node (node (lf 783713206178758790) (lf 8855392024062220468288) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135802505322647) (lf 6789149491433807593480) (lf 135802505322647) (lf 135802505322647)) (node (lf 1827037) (lf 1098979471933440056) (lf 1827037) (lf 1827037)) (lf 7584096321)) (node (node (lf 1302683) (lf 1130494775330652172) (lf 1302683) (lf 1302683)) (node (lf 8523341855) (lf 792710505600253964) (lf 8523341855) (lf 8523341855)) (lf 1990885) (lf 3375437)) (node (node (lf 7046897673) (lf 1062939682415673380) (lf 7046897673) (lf 7046897673)) (node (lf 57729796874249) (lf 6789194535126662774806) (lf 57729796874249) (lf 57729796874249)) (lf 110016824881924623630630988) (lf 112160655638556))) (node (node (node (lf 1122313) (lf 112160655638556) (lf 1122313) (lf 1122313)) (node (lf 12282405043) (lf 1130533263338471512) (lf 12282405043) (lf 12282405043)) (node (lf 9003002018649834406084) (lf 8560172046994641551398) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 13798732086116386390070)) (node (node (lf 1225005487863463944) (lf 9298239989218691383372) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 12886417590) (lf 7231952413996934955016) (lf 12886417590) (lf 12886417590)) (node (lf 6510321741) (lf 1044943972181082182) (lf 6510321741) (lf 6510321741)) (lf 3277077)) (node (node (lf 14966579343) (lf 1130493675953225742) (lf 14966579343) (lf 14966579343)) (node (lf 12953559225) (lf 7969669057857863204878) (lf 12953559225) (lf 12953559225)) (lf 16443580645) (lf 3342681)) (node (node (lf 90673421184014633310388236) (lf 1044926383417786406) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1044953874296258696) (lf 1107967979624726550) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 139104127590605) (lf 100067101294636)))) (node (node (node (node (lf 1204357) (lf 116560447045686) (lf 1204357) (lf 1204357)) (node (lf 8707709976289488437388) (lf 1062946279485440048) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 990904631520952460) (lf 9076590807967389319204) (lf 990904631520952460) (lf 990904631520952460)) (lf 7584211025)) (node (node (lf 7453250302387237781643) (lf 105564659515436) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702591025317) (lf 5534662808028219293704) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415303) (lf 8560172052492199690288) (lf 135804250415303) (lf 135804250415303)) (lf 2089211)) (node (node (lf 117110136348821) (lf 1130493675550572552) (lf 117110136348821) (lf 117110136348821)) (node (lf 2056363) (lf 9076689871766028861448) (lf 2056363) (lf 2056363)) (lf 6510338135) (lf 3326247)) (node (node (lf 3691372583) (lf 1130504671472320532) (lf 3691372583) (lf 3691372583)) (node (lf 127008023060679) (lf 8560081961807954444302) (lf 127008023060679) (lf 127008023060679)) (lf 16577798375) (lf 3244399))) (node (node (node (lf 10000375941) (lf 138551887888456) (lf 10000375941) (lf 10000375941)) (node (lf 855780697969082534) (lf 1130533261190987832) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 794705) (lf 972867685371740196) (lf 794705) (lf 794705)) (lf 16175136944)) (node (node (lf 918820095354028164) (lf 8855355988668131672116) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 93696104730989123407855638) (lf 6125057697579801018376) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549291054346977352) (lf 7305793459875714990136) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 1148555360443547838)) (node (node (lf 100615985488007) (lf 1130531058946473992) (lf 100615985488007) (lf 100615985488007)) (node (lf 12685058221) (lf 6789041407241773760524) (lf 12685058221) (lf 12685058221)) (lf 1843297) (lf 3547567)) (node (node (lf 3825524745) (lf 828752501791981604) (lf 3825524745) (lf 3825524745)) (node (lf 44535120453641) (lf 6789140490831622602772) (lf 44535120453641) (lf 44535120453641)) (lf 131957033582792) (lf 3219847))) (node (node (node (lf 4765048839) (lf 138553498501216) (lf 4765048839) (lf 4765048839)) (node (lf 532529) (lf 108862053924934) (lf 532529) (lf 532529)) (node (lf 64327403610181) (lf 792724799251415078) (lf 64327403610181) (lf 64327403610181)) (lf 139104664461493)) (node (node (lf 95668115988614) (lf 131954281152576) (lf 95668115988614) (lf 95668115988614)) (node (lf 9076653869361651925142) (lf 8560036922513145774088) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810587) (lf 1044936276002537528) (lf 1810587) (lf 1810587)) (lf 3187075)) (node (node (lf 10478164998020038606868) (lf 1130504670935449612) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 17114341567) (lf 7305739392490930634764) (lf 17114341567) (lf 17114341567)) (lf 133056612319460) (lf 3539277)) (node (node (lf 11611234443) (lf 792724804284579878) (lf 11611234443) (lf 11611234443)) (node (lf 110514274869385) (lf 9076590800270807924758) (lf 110514274869385) (lf 110514274869385)) (lf 139104396091627) (lf 138548935098396))) (node (node (node (lf 9195012228) (lf 94568603549726) (lf 9195012228) (lf 9195012228)) (node (lf 16308953267) (lf 138004279443560) (lf 16308953267) (lf 16308953267)) (node (lf 9003002017000365523092) (lf 1044926379995037734) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 140204310421719)) (node (node (lf 1225023082331209736) (lf 139652204838996) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 1007677) (lf 8560117987306438590472) (lf 1007677) (lf 1007677)) (node (lf 8389369941) (lf 9076843028238220197958) (lf 8389369941) (lf 8389369941)) (lf 3326231)) (node (node (lf 15101075615) (lf 1130500273023090702) (lf 15101075615) (lf 15101075615)) (node (lf 1613893) (lf 7231862345302922264590) (lf 1613893) (lf 1613893)) (lf 15906676933) (lf 3318163)) (node (node (lf 130304007577771) (lf 137999850258470) (lf 130304007577771) (lf 130304007577771)) (node (lf 13758980235) (lf 7305658340891777351716) (lf 13758980235) (lf 13758980235)) (lf 9298240007368016167116) (lf 131952938975276)))) (node (node (node (node (lf 80273610948740) (lf 139650191573046) (lf 80273610948740) (lf 80273610948740)) (node (lf 61026184060943) (lf 1098975076504469552) (lf 61026184060943) (lf 61026184060943)) (node (lf 1062970472097415308) (lf 8560118002699601379364) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 62129722695761)) (node (node (lf 3020136461) (lf 139649520484396) (lf 3020136461) (lf 3020136461)) (node (lf 9002857885867424759972) (lf 6789041405042750504968) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116066455) (lf 9076689893756261417008) (lf 135804116066455) (lf 135804116066455)) (lf 8389566573)) (node (node (lf 954862087049461892) (lf 1130500272620437512) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362575901) (lf 1098953083654373384) (lf 4362575901) (lf 4362575901)) (lf 778327) (lf 3506477)) (node (node (lf 127005875298439) (lf 1130537656821645332) (lf 127005875298439) (lf 127005875298439)) (node (lf 126458200129735) (lf 828740402130911246) (lf 126458200129735) (lf 126458200129735)) (lf 16577781927) (lf 3482023))) (node (node (node (lf 13221666949) (lf 138552156323916) (lf 13221666949) (lf 13221666949)) (node (lf 855780147877691534) (lf 1130512371275055172) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7583965261) (lf 1098968476817162276) (lf 7583965261) (lf 7583965261)) (lf 16577896691)) (node (node (lf 3154370575) (lf 139650057355316) (lf 3154370575) (lf 3154370575)) (node (lf 105015777091735) (lf 7305649318299359805448) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709622509769) (lf 7969885253729721565240) (lf 123709622509769) (lf 123709622509769)) (lf 8523849825)) (node (node (lf 819742003734659206) (lf 1130537656016338952) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16980091053) (lf 9002650696090946486284) (lf 16980091053) (lf 16980091053)) (lf 123709958095064) (lf 3260741)) (node (node (lf 3288637449) (lf 1130512369127571492) (lf 3288637449) (lf 3288637449)) (node (lf 48933703852101) (lf 8560117993903508357140) (lf 48933703852101) (lf 48933703852101)) (lf 15906726091) (lf 3383707))) (node (node (node (lf 13355786375) (lf 139654083887216) (lf 13355786375) (lf 13355786375)) (node (lf 132504104607919) (lf 138003205521488) (lf 132504104607919) (lf 132504104607919)) (node (lf 102762974726248130400632852) (lf 792724801264680998) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1135041812513849524)) (node (node (lf 5435940877) (lf 9371864833728054919240) (lf 5435940877) (lf 5435940877)) (node (lf 1515577) (lf 6789194527430081380360) (lf 1515577) (lf 1515577)) (node (lf 1826971) (lf 7969885260326791331908) (lf 1826971) (lf 1826971)) (lf 3449251)) (node (node (lf 12684861581) (lf 1044920335097200652) (lf 12684861581) (lf 12684861581)) (node (lf 12819226783) (lf 9002839847275296391180) (lf 12819226783) (lf 12819226783)) (lf 7047258181) (lf 3539285)) (node (node (lf 1053937981860438154) (lf 882796796832153638) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 128107668906181) (lf 7969822184643240591382) (lf 128107668906181) (lf 128107668906181)) (lf 139104127639725) (lf 105563719991326))) (node (node (node (lf 13422895238) (lf 95668115193886) (lf 13422895238) (lf 13422895238)) (node (lf 31339638464533) (lf 1108015261108060268) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106587159) (lf 9003056034351061729318) (lf 48934106587159) (lf 48934106587159)) (lf 140204310323383)) (node (node (lf 14161191059) (lf 131956428636256) (lf 14161191059) (lf 14161191059)) (node (lf 1548467) (lf 9076626821371245559816) (lf 1548467) (lf 1548467)) (node (lf 8389369885) (lf 1062977062656868432) (lf 8389369885) (lf 8389369885)) (lf 3473693)) (node (node (lf 15033958558) (lf 85221681266702) (lf 15033958558) (lf 15033958558)) (node (lf 11953940565910847266820) (lf 8560027918612425900046) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 15369543845) (lf 3162467)) (node (node (lf 97318390243469) (lf 1130504673351368752) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388872717) (lf 8707610890496253411364) (lf 44535388872717) (lf 44535388872717)) (lf 69826572574827) (lf 98967723868206)))) (node (node (node (node (lf 1409392645) (lf 123158187999296) (lf 1409392645) (lf 1409392645)) (node (lf 97318524510375) (lf 891813891691561016) (lf 97318524510375) (lf 97318524510375)) (node (lf 7449665551) (lf 882795692287361060) (lf 7449665551) (lf 7449665551)) (lf 7584161873)) (node (node (lf 95118293049483) (lf 8855301942174068244526) (lf 95118293049483) (lf 95118293049483)) (node (lf 9002857885867424645268) (lf 8559928836122088685576) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076770979996205891734) (lf 96764405874736) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1139548161054703804)) (node (node (lf 47832447049751) (lf 1130511267736879112) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107765) (lf 1044909887723470856) (lf 8389107765) (lf 8389107765)) (lf 778271) (lf 3391797)) (node (node (lf 126456052375686) (lf 828747553654112278) (lf 126456052375686) (lf 126456052375686)) (node (lf 126458200121478) (lf 9002839848374808018958) (lf 126458200121478) (lf 126458200121478)) (lf 7047258185) (lf 3162487))) (node (node (node (lf 1543577607) (lf 1736788) (lf 1543577607) (lf 1543577607)) (node (lf 3288719405) (lf 1130533261996294212) (lf 3288719405) (lf 3288719405)) (node (lf 14430150867) (lf 8707908128071660404772) (lf 14430150867) (lf 14430150867)) (lf 16577880243)) (node (node (lf 2080497675) (lf 123157516910646) (lf 2080497675) (lf 2080497675)) (node (lf 135802102669463) (lf 8707601867903835865096) (lf 135802102669463) (lf 135802102669463)) (node (lf 123159866687688) (lf 9076689898154307928120) (lf 123159866687688) (lf 123159866687688)) (lf 8523620417)) (node (node (lf 963870386419851398) (lf 1130481581190922252) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4228309039) (lf 7305649320498383061004) (lf 4228309039) (lf 4228309039)) (lf 942183) (lf 3227975)) (node (node (lf 7046733833) (lf 137999715794980) (lf 7046733833) (lf 7046733833)) (node (lf 48933166948361) (lf 738672807629848598) (lf 48933166948361) (lf 48933166948361)) (lf 1941613) (lf 95667980976156))) (node (node (node (lf 11208417415) (lf 86871887822876) (lf 11208417415) (lf 11208417415)) (node (lf 1080969475564880044) (lf 138004547862608) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 134704738771141) (lf 8560118003799113007142) (lf 134704738771141) (lf 134704738771141)) (lf 69826975260759)) (node (node (lf 3288440841) (lf 139651399532616) (lf 3288440841) (lf 3288440841)) (node (lf 4362543157) (lf 7969786148149640167432) (lf 4362543157) (lf 4362543157)) (node (lf 2056395) (lf 1044942872669454404) (lf 2056395) (lf 2056395)) (lf 3408145)) (node (node (lf 10551960982613777399830) (lf 85221547294732) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11806208975238779568176) (lf 6051207674188580175886) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 7852564549) (lf 3211609)) (node (node (lf 59926672416781) (lf 91269867634726) (lf 59926672416781) (lf 59926672416781)) (node (lf 1044953874296258756) (lf 9076626829067826954262) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 132507057823917) (lf 138549069316126))) (node (node (node (lf 2885804043) (lf 7896026205547059920926) (lf 2885804043) (lf 2885804043)) (node (lf 93091568025198314593337364) (lf 5239505895649074839560) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426915254295) (lf 7305739412282139934768) (lf 65426915254295) (lf 65426915254295)) (lf 1144050111280365750)) (node (node (lf 46732801122323) (lf 139654083887216) (lf 46732801122323) (lf 46732801122323)) (node (lf 1564851) (lf 8560172030501967134728) (lf 1564851) (lf 1564851)) (node (lf 15101304989) (lf 1108015258624950352) (lf 15101304989) (lf 15101304989)) (lf 3408159)) (node (node (lf 99517413499013) (lf 1062934733740933134) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026937276964864197) (lf 6494001589552452780046) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 7047274567) (lf 3211625)) (node (node (lf 130304007577741) (lf 1130512369932877872) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886871749) (lf 7231916400593078714404) (lf 130305886871749) (lf 130305886871749)) (lf 110621361578709332567834670) (lf 131953073193006))))) (node (node (node (node (node (lf 1161938600137375748) (lf 1474612) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 8707655931444491223180) (lf 1130522265537675312) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886822541) (lf 8707655926492527198244) (lf 130305886822541) (lf 130305886822541)) (lf 7584211049)) (node (node (lf 11476787339) (lf 7527055302971760164908) (lf 11476787339) (lf 11476787339)) (node (lf 103916265447573) (lf 630578719991365640) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441748119) (lf 9076626843361478115376) (lf 119311441748119) (lf 119311441748119)) (lf 1024123)) (node (node (lf 10182981059645553156100) (lf 1130481580922486792) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1466523) (lf 7969885227341442498568) (lf 1466523) (lf 1466523)) (lf 14832738461) (lf 3162407)) (node (node (lf 125355869642884) (lf 747682760227078164) (lf 125355869642884) (lf 125355869642884)) (node (lf 1630279) (lf 747675610851360782) (lf 1630279) (lf 1630279)) (lf 7986798663) (lf 3309933))) (node (node (node (lf 10000343173) (lf 112163608428616) (lf 10000343173) (lf 10000343173)) (node (lf 96218744414351) (lf 1130522266074546232) (lf 96218744414351) (lf 96218744414351)) (node (lf 663629) (lf 8707755005684329529380) (lf 663629) (lf 663629)) (lf 132506990739632)) (node (node (lf 112711552835717) (lf 138550143057966) (lf 112711552835717) (lf 112711552835717)) (node (lf 30239992635415) (lf 675614716265152520) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287348809) (lf 1044931877956026416) (lf 53332287348809) (lf 53332287348809)) (lf 8523800687)) (node (node (lf 100615985488019) (lf 972862740790706184) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953559213) (lf 6051171644292049518604) (lf 12953559213) (lf 12953559213)) (lf 17114587351) (lf 3350935)) (node (node (lf 3825606695) (lf 1130494776941264932) (lf 3825606695) (lf 3825606695)) (node (lf 40136939708425) (lf 78072708202510) (lf 40136939708425) (lf 40136939708425)) (lf 131957033582820) (lf 3342711))) (node (node (node (lf 4764852231) (lf 139652339056726) (lf 4764852231) (lf 4764852231)) (node (lf 7583703085) (lf 1130531063107223622) (lf 7583703085) (lf 7583703085)) (node (lf 1089988771796639890) (lf 6789194543922755797030) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 13724904574675183108148)) (node (node (lf 86871016292486) (lf 116561118134336) (lf 86871016292486) (lf 86871016292486)) (node (lf 135801968320663) (lf 7305658325498614562824) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810643) (lf 1107986671322398776) (lf 1810643) (lf 1810643)) (lf 1729451534465237088)) (node (node (lf 1269907) (lf 792718755963994124) (lf 1269907) (lf 1269907)) (node (lf 12953575607) (lf 8560081960708442816524) (lf 12953575607) (lf 12953575607)) (lf 1925351) (lf 3391821)) (node (node (lf 1400875) (lf 90170356252708) (lf 1400875) (lf 1400875)) (node (lf 57730333745161) (lf 7305703369191469744150) (lf 57730333745161) (lf 57730333745161)) (lf 110016824881924623630630956) (lf 117658213859356))) (node (node (node (lf 73735) (lf 116558702215196) (lf 73735) (lf 73735)) (node (lf 12148170899) (lf 138003205701720) (lf 12148170899) (lf 12148170899)) (node (lf 8117540287063797563540) (lf 891803991053746214) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 13798732086116386258998)) (node (node (lf 1225023080049508360) (lf 139651667968076) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 12886417588) (lf 7305739390291907379208) (lf 12886417588) (lf 12886417588)) (node (lf 8389402717) (lf 1098987168514834502) (lf 8389402717) (lf 8389402717)) (lf 3162391)) (node (node (lf 8191210140077751713934) (lf 747682759824424974) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559217) (lf 6125057700878335901710) (lf 12953559217) (lf 12953559217)) (lf 15638241477) (lf 3359067)) (node (node (lf 90673421238059478307651596) (lf 1130531060959739942) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1044953874296242312) (lf 9076770944255903072278) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 139104127590573) (lf 105564659515436)))) (node (node (node (node (lf 1138823) (lf 117659958689846) (lf 1138823) (lf 1138823)) (node (lf 1433647) (lf 1130533260654116912) (lf 1433647) (lf 1433647)) (node (lf 1062962225558880396) (lf 7305739405685070168100) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 7584210993)) (node (node (lf 1155085) (lf 112161729380396) (lf 1155085) (lf 1155085)) (node (lf 134702591025301) (lf 6051171642093026263048) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441649815) (lf 891809488611885104) (lf 119311441649815) (lf 119311441649815)) (lf 2056435)) (node (node (lf 810733704834072708) (lf 747682759421771784) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 2056347) (lf 972852292208951304) (lf 2056347) (lf 2056347)) (lf 794719) (lf 3375405)) (node (node (lf 10847144912193109417990) (lf 137998642053140) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 118210990497927) (lf 792711607125147662) (lf 118210990497927) (lf 118210990497927)) (lf 15638257863) (lf 3285391))) (node (node (node (lf 11074117765) (lf 117661435084876) (lf 11074117765) (lf 11074117765)) (node (lf 792729753094504590) (lf 101165472530488) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 925777) (lf 1044925280483409956) (lf 925777) (lf 925777)) (lf 132506990739632)) (node (node (lf 918828891447050372) (lf 116560312827956) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101717107957927) (lf 6493992579054663139336) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549291054346960968) (lf 882806687403638840) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 140204511576254)) (node (node (lf 118208171532423) (lf 1130533257969762312) (lf 118208171532423) (lf 118208171532423)) (node (lf 12685058205) (lf 7231763265011608305676) (lf 12685058205) (lf 12685058205)) (lf 6510288977) (lf 3178821)) (node (node (lf 7046897703) (lf 1130504672546062372) (lf 7046897703) (lf 7046897703)) (node (lf 57730333745223) (lf 7305649324896429572116) (lf 57730333745223) (lf 57730333745223)) (lf 131957033566408) (lf 3416479))) (node (node (node (lf 9597689991) (lf 139653010145376) (lf 9597689991) (lf 9597689991)) (node (lf 925745) (lf 138001997742150) (lf 925745) (lf 925745)) (node (lf 48933972254741) (lf 7969786164642314584102) (lf 48933972254741) (lf 48933972254741)) (lf 139104664330421)) (node (node (lf 783713206178758790) (lf 138551351017536) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9076626847213796245654) (lf 8707610875103090622472) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827027) (lf 9076861034940148318264) (lf 1827027) (lf 1827027)) (lf 3195139)) (node (node (lf 10478164998020038606860) (lf 1130512367516958732) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12819292335) (lf 828739302619283468) (lf 12819292335) (lf 12819292335)) (lf 1876069) (lf 3359055)) (node (node (lf 15772000427) (lf 1130500274633703462) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906183) (lf 7231952421693516349462) (lf 128107668906183) (lf 128107668906183)) (lf 132507057873101) (lf 139648446742556))) (node (node (node (lf 109960357789828) (lf 7084333437505344225310) (lf 109960357789828) (lf 109960357789828)) (node (lf 16308920467) (lf 129752774852716) (lf 16308920467) (lf 16308920467)) (node (lf 9003002018649834291348) (lf 91266847735846) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 140204310421687)) (node (node (lf 1204243) (lf 123159664394326) (lf 1204243) (lf 1204243)) (node (lf 516139) (lf 8707691939896383438856) (lf 516139) (lf 516139)) (node (lf 6241820701) (lf 9076861042636729712710) (lf 6241820701) (lf 6241820701)) (lf 3375389)) (node (node (lf 15101075613) (lf 828747553117241358) (lf 15101075613) (lf 15101075613)) (node (lf 11953940565911115726917) (lf 7305649321597894688782) (lf 11953940565911115726917) (lf 11953940565911115726917)) (lf 15906676901) (lf 3375457)) (node (node (lf 95119232770189) (lf 1130537658029604902) (lf 95119232770189) (lf 95119232770189)) (node (lf 128656552321162) (lf 747687703466000420) (lf 128656552321162) (lf 128656552321162)) (lf 9298240007368016167084) (lf 1409068)))) (node (node (node (node (lf 1089541) (lf 109964048269376) (lf 1089541) (lf 1089541)) (node (lf 61026049777679) (lf 1107982275759226928) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449747527) (lf 8707691955289546227748) (lf 7449747527) (lf 7449747527)) (lf 62129722695729)) (node (node (lf 5167620109) (lf 7896026214343152943150) (lf 5167620109) (lf 5167620109)) (node (lf 9002857885867424759956) (lf 7231763262812585050120) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061571270) (lf 972874282441506864) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 114852565098911132447113276)) (node (node (lf 954862087519248516) (lf 828747552714588168) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 8389140541) (lf 1107960283043332104) (lf 8389140541) (lf 8389140541)) (lf 8523604055) (lf 3457327)) (node (node (lf 100067236438150) (lf 738675561106538518) (lf 100067236438150) (lf 100067236438150)) (node (lf 117661167575174) (lf 7969822180245194080270) (lf 117661167575174) (lf 117661167575174)) (lf 15503777959) (lf 3178869))) (node (node (node (lf 13221798021) (lf 139651667968076) (lf 13221798021) (lf 13221798021)) (node (lf 1450033) (lf 138001863278660) (lf 1450033) (lf 1450033)) (node (lf 6510223433) (lf 1107975676206120996) (lf 6510223433) (lf 6510223433)) (lf 16443662547)) (node (node (lf 253967) (lf 105565330604086) (lf 253967) (lf 253967)) (node (lf 135802505339063) (lf 738665111048454152) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709622493385) (lf 8560181064089500958776) (lf 123709622493385) (lf 123709622493385)) (lf 8523849793)) (node (node (lf 963857191810515078) (lf 1107970729612066824) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 16980091037) (lf 6789068428839538032652) (lf 16980091037) (lf 16980091037)) (lf 843877) (lf 3293509)) (node (node (lf 7046832165) (lf 90165322481691) (lf 7046832165) (lf 7046832165)) (node (lf 57729796874309) (lf 6125057705276382412822) (lf 57729796874309) (lf 57729796874309)) (lf 15906726059) (lf 3244417))) (node (node (node (lf 10134610055) (lf 2064508) (lf 10134610055) (lf 10134610055)) (node (lf 132504104607917) (lf 127553751547984) (lf 132504104607917) (lf 132504104607917)) (node (lf 119311307530437) (lf 7305739406784581795878) (lf 119311307530437) (lf 119311307530437)) (lf 1103514964915290292)) (node (node (lf 3288457225) (lf 7896161336625625464904) (lf 3288457225) (lf 3288457225)) (node (lf 35737953558581) (lf 7231916385199915925512) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728715) (lf 8560181070686570725444) (lf 1728715) (lf 1728715)) (lf 3482023)) (node (node (lf 14832345229) (lf 1130531059214909452) (lf 14832345229) (lf 14832345229)) (node (lf 17114325167) (lf 9076626823570268815372) (lf 17114325167) (lf 17114325167)) (lf 7852630117) (lf 3359063)) (node (node (lf 1417261) (lf 1130511269750145062) (lf 1417261) (lf 1417261)) (node (lf 119310502109321) (lf 8560117995003019984918) (lf 119310502109321) (lf 119310502109321)) (lf 130307900154029) (lf 112160789856286))) (node (node (node (lf 13422895236) (lf 9297942726354516951070) (lf 13422895236) (lf 13422895236)) (node (lf 64325255864357) (lf 1130538762238869612) (lf 64325255864357) (lf 64325255864357)) (node (lf 52232775720983) (lf 9076843010646034153510) (lf 52232775720983) (lf 52232775720983)) (lf 140204310192311)) (node (node (lf 14161207443) (lf 138553498501216) (lf 14161207443) (lf 14161207443)) (node (lf 1548459) (lf 7305793433487435923464) (lf 1548459) (lf 1548459)) (node (lf 15101305045) (lf 127550731649104) (lf 15101305045) (lf 15101305045)) (lf 3490077)) (node (node (lf 15033958556) (lf 137998239399950) (lf 15033958556) (lf 15033958556)) (node (lf 117111747322053) (lf 738668411596603406) (lf 117111747322053) (lf 117111747322053)) (lf 1892455) (lf 3195235)) (node (node (lf 130304007577765) (lf 882802294390292528) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928551661581) (lf 747687705479266340) (lf 59928551661581) (lf 59928551661581)) (lf 8523751535) (lf 100067235512366)))) (node (node (node (node (lf 4630618117) (lf 131954281152576) (lf 4630618117) (lf 4630618117)) (node (lf 97318524510351) (lf 1130512370469748792) (lf 97318524510351) (lf 97318524510351)) (node (lf 12322848423588385046542) (lf 8560172045895129923620) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 62129454063665)) (node (node (lf 112710479093899) (lf 7822320302841473335342) (lf 112710479093899) (lf 112710479093899)) (node (lf 1499191) (lf 6789068426640514777096) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061472918) (lf 1107982273275887664) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1139548161054572732)) (node (node (lf 10256632915856606773254) (lf 891797947497889800) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4094009373) (lf 9003056017858387312648) (lf 4094009373) (lf 4094009373)) (lf 8523603999) (lf 3424565)) (node (node (lf 3288653861) (lf 891797948437413910) (lf 3288653861) (lf 3288653861)) (node (lf 1646665) (lf 9076626824669780443150) (lf 1646665) (lf 1646665)) (lf 7584161865) (lf 3211639))) (node (node (node (lf 2617319431) (lf 138552693194836) (lf 2617319431) (lf 2617319431)) (node (lf 62125695688749) (lf 138001863524420) (lf 62125695688749) (lf 62125695688749)) (node (lf 14295916691) (lf 1044925280886259748) (lf 14295916691) (lf 14295916691)) (lf 9224480056519836713138)) (node (node (lf 3154370575) (lf 131953610063926) (lf 3154370575) (lf 3154370575)) (node (lf 100617327796375) (lf 738665113061720072) (lf 100617327796375) (lf 100617327796375)) (node (lf 123159866671304) (lf 1044936275599687736) (lf 123159866671304) (lf 123159866671304)) (lf 8389533793)) (node (node (lf 237595) (lf 1130484879725854732) (lf 237595) (lf 237595)) (node (lf 4228309023) (lf 738667310071709708) (lf 4228309023) (lf 4228309023)) (lf 1594336947366314084) (lf 3260743)) (node (node (lf 3825606665) (lf 972867689868099620) (lf 3825606665) (lf 3825606665)) (node (lf 57729259970569) (lf 8560027923010472411158) (lf 57729259970569) (lf 57729259970569)) (lf 68726792478797) (lf 98966515908636))) (node (node (node (lf 13355901063) (lf 94568469331996) (lf 13355901063) (lf 13355901063)) (node (lf 131954281685166) (lf 16845226064) (lf 131954281685166) (lf 131954281685166)) (node (lf 119311307415701) (lf 828753598283710502) (lf 119311307415701) (lf 119311307415701)) (lf 69826975260727)) (node (node (lf 5435924489) (lf 116561923440716) (lf 5435924489) (lf 5435924489)) (node (lf 106115288719541) (lf 8560081958509419560968) (lf 106115288719541) (lf 106115288719541)) (node (lf 1663131) (lf 1098986069003206724) (lf 1663131) (lf 1663131)) (lf 3457297)) (node (node (lf 10551960982613777399822) (lf 137998105427980) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575609) (lf 6124994650483552600078) (lf 12953575609) (lf 12953575609)) (lf 7852564517) (lf 3227993)) (node (node (lf 59926403915789) (lf 137999850012710) (lf 59926403915789) (lf 59926403915789)) (node (lf 972888033719779464) (lf 891795194960723990) (lf 972888033719779464) (lf 972888033719779464)) (lf 139104396091597) (lf 139648580960286))) (node (node (node (lf 5033287691) (lf 112160789856286) (lf 5033287691) (lf 5033287691)) (node (lf 101716973740197) (lf 6051162634893771505672) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426780905495) (lf 828759093828583472) (lf 65426780905495) (lf 65426780905495)) (lf 1144050111280234678)) (node (node (lf 46732801187861) (lf 139654889193596) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564843) (lf 882780301137838088) (lf 1564843) (lf 1564843)) (node (lf 14832804045) (lf 135247849963600) (lf 14832804045) (lf 14832804045)) (lf 3440927)) (node (node (lf 125906229502117) (lf 85221681512462) (lf 125906229502117) (lf 125906229502117)) (node (lf 954875284611965060) (lf 6789149494732342476814) (lf 954875284611965060) (lf 954875284611965060)) (lf 7047274535) (lf 3309929)) (node (node (lf 103915460010125) (lf 96767425773616) (lf 103915460010125) (lf 103915460010125)) (node (lf 112713566560397) (lf 7305703376888051138596) (lf 112713566560397) (lf 112713566560397)) (lf 1974385) (lf 1425454))))) (node (node (node (node (node (lf 1106053) (lf 138550545711156) (lf 1106053) (lf 1106053)) (node (lf 8707709976289488486540) (lf 1044931880975925296) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306960629901) (lf 792723701753053220) (lf 130306960629901) (lf 130306960629901)) (lf 62129856913489)) (node (node (lf 13624270987) (lf 8265006130714777223212) (lf 13624270987) (lf 13624270987)) (node (lf 134702859493557) (lf 7969624018563054534664) (lf 134702859493557) (lf 134702859493557)) (node (lf 122610110881991) (lf 7305793455477668479024) (lf 122610110881991) (lf 122610110881991)) (lf 1040507)) (node (node (lf 99516339626131) (lf 698140414741495816) (lf 99516339626131) (lf 99516339626131)) (node (lf 2056371) (lf 8560181037701221892104) (lf 2056371) (lf 2056371)) (lf 16980353181) (lf 3211559)) (node (node (lf 125356406513796) (lf 792718756500865044) (lf 125356406513796) (lf 125356406513796)) (node (lf 5839069255) (lf 6789194530728616263694) (lf 5839069255) (lf 5839069255)) (lf 7986798631) (lf 3162479))) (node (node (node (lf 11074084997) (lf 117661166649416) (lf 11074084997) (lf 11074084997)) (node (lf 105015105872015) (lf 1044936279022436408) (lf 105015105872015) (lf 105015105872015)) (node (lf 663625) (lf 891802893555384356) (lf 663625) (lf 663625)) (lf 132506990739632)) (node (node (lf 112711552966797) (lf 139649654702126) (lf 112711552966797) (lf 112711552966797)) (node (lf 34638307581975) (lf 7969669054559328321544) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691792317210438565960) (lf 9076861030542101807152) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 140204511772894)) (node (node (lf 118208171532435) (lf 1130522262853320712) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953559197) (lf 6124958620587021942796) (lf 12953559197) (lf 12953559197)) (lf 14967038111) (lf 3375425)) (node (node (lf 3288653833) (lf 792723704772952100) (lf 3288653833) (lf 3288653833)) (node (lf 48933703852103) (lf 9076861011850404134926) (lf 48933703852103) (lf 48933703852103)) (lf 1080992019110461640) (lf 3449251))) (node (node (node (lf 2617434119) (lf 131956428636256) (lf 2617434119) (lf 2617434119)) (node (lf 4362477613) (lf 1062958374113345606) (lf 4362477613) (lf 4362477613)) (node (lf 1744981) (lf 7231916401692590342182) (lf 1744981) (lf 1744981)) (lf 139104664576213)) (node (node (lf 95667109314694) (lf 117660629778496) (lf 95667109314694) (lf 95667109314694)) (node (lf 7010591510958326464662) (lf 747672310303211528) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810635) (lf 8560262128882793775160) (lf 1810635) (lf 1810635)) (lf 1729451533659799616)) (node (node (lf 1269899) (lf 1130500272888872972) (lf 1269899) (lf 1269899)) (node (lf 12953575599) (lf 792710507613519884) (lf 12953575599) (lf 12953575599)) (lf 1990887) (lf 3457357)) (node (node (lf 3154485291) (lf 1130537657895387172) (lf 3154485291) (lf 3154485291)) (node (lf 119310502125765) (lf 792716003158392854) (lf 119310502125765) (lf 119310502125765)) (lf 110016382146554406048989228) (lf 131951865233436))) (node (node (node (lf 73733) (lf 131951865233436) (lf 73733) (lf 73733)) (node (lf 16308936883) (lf 1130533264412213352) (lf 16308936883) (lf 16308936883)) (node (lf 9003002018649834406036) (lf 8560181054193896308774) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 13798700558169410289718)) (node (node (lf 1225023082331226124) (lf 8855401042256591503444) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 499755) (lf 828737103596027912) (lf 499755) (lf 499755)) (node (lf 6510321693) (lf 1107994367903793222) (lf 6510321693) (lf 6510321693)) (lf 3211543)) (node (node (lf 12953313437) (lf 1130494775464869902) (lf 12953313437) (lf 12953313437)) (node (lf 12953526449) (lf 6493992582353198022670) (lf 12953526449) (lf 12953526449)) (lf 15638241445) (lf 3473755)) (node (node (lf 90673421238059478307602444) (lf 1130533259983028262) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 630859) (lf 6494001601647080685604) (lf 630859) (lf 630859)) (lf 130307497500845) (lf 112161729380396)))) (node (node (node (node (lf 1204359) (lf 1490998) (lf 1204359) (lf 1204359)) (node (lf 26941189316623) (lf 96767426019376) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062970472097464460) (lf 828752496758816804) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 62129856716849)) (node (node (lf 5167489035) (lf 9371864818334892130348) (lf 5167489035) (lf 5167489035)) (node (lf 134702322458773) (lf 6124958618387998687240) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415255) (lf 7969885249331675054128) (lf 135804250415255) (lf 135804250415255)) (lf 2056427)) (node (node (lf 954848892909928580) (lf 1130494775062216712) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9224227824150015983770) (lf 1044909887320621064) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 8523620447) (lf 3391789)) (node (node (lf 100617059360903) (lf 1130533258775068692) (lf 100617059360903) (lf 100617059360903)) (node (lf 127007083520135) (lf 7231952417295469838350) (lf 127007083520135) (lf 127007083520135)) (lf 15638257831) (lf 3309935))) (node (node (node (lf 13221601413) (lf 131955086458956) (lf 13221601413) (lf 13221601413)) (node (lf 855780697969082510) (lf 138001058218040) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 5436448841) (lf 1062939679261327396) (lf 5436448841) (lf 5436448841)) (lf 1990771)) (node (node (lf 918828892453707914) (lf 131953475846196) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 135802102669491) (lf 6789140484234552836104) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709622509781) (lf 8560172056890246201400) (lf 123709622509781) (lf 123709622509781)) (lf 1148555360443547838)) (node (node (lf 118209782210711) (lf 85221278859272) (lf 118209782210711) (lf 118209782210711)) (node (lf 16980091061) (lf 639588118269378572) (lf 16980091061) (lf 16980091061)) (lf 12986944728738600517712) (lf 3195205)) (node (node (lf 7046750217) (lf 882795697320525860) (lf 7046750217) (lf 7046750217)) (node (lf 48933166964745) (lf 738671708118220820) (lf 48933166964745) (lf 48933166964745)) (lf 1925227) (lf 3506557))) (node (node (node (lf 10134560903) (lf 1966192) (lf 10134560903) (lf 10134560903)) (node (lf 106114751783085) (lf 1130537660177088582) (lf 106114751783085) (lf 106114751783085)) (node (lf 64327403610133) (lf 8560081975002093977638) (lf 64327403610133) (lf 64327403610133)) (lf 1135041812513980628)) (node (node (lf 1006739465) (lf 139650862661696) (lf 1006739465) (lf 1006739465)) (node (lf 9076653869361651826838) (lf 747672312316477448) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827019) (lf 1107986671322644536) (lf 1827019) (lf 1827019)) (lf 3219847)) (node (node (lf 10537312397) (lf 85221547048972) (lf 10537312397) (lf 10537312397)) (node (lf 12819292319) (lf 7969822179145682452492) (lf 12819292319) (lf 12819292319)) (lf 7315726437) (lf 3457359)) (node (node (lf 11745452171) (lf 828753601303609382) (lf 11745452171) (lf 11745452171)) (node (lf 119310502125705) (lf 7305739397988488773654) (lf 119310502125705) (lf 119310502125705)) (lf 132507057873069) (lf 94568603549726))) (node (node (node (lf 109960357789828) (lf 7379481342685233922078) (lf 109960357789828) (lf 109960357789828)) (node (lf 1089971177462849682) (lf 138004547879020) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1761367) (lf 8560262118987189125158) (lf 1761367) (lf 1761367)) (lf 135805995245751)) (node (node (lf 1543675923) (lf 131955757547606) (lf 1543675923) (lf 1543675923)) (node (lf 94905178124558540946620442) (lf 828737105609293832) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369933) (lf 1044953867785797712) (lf 8389369933) (lf 8389369933)) (lf 3391773)) (node (node (lf 12886196380) (lf 1130511268139532302) (lf 12886196380) (lf 12886196380)) (node (lf 11953868503918762827780) (lf 738668409583337486) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 16443547845) (lf 3408225)) (node (node (lf 130303739125925) (lf 1130538757541249062) (lf 130303739125925) (lf 130303739125925)) (node (lf 1679437) (lf 7969741127546529169444) (lf 1679437) (lf 1679437)) (lf 8855504637150434525356) (lf 138550008840236)))) (node (node (node (node (lf 1409359877) (lf 112163071557696) (lf 1409359877) (lf 1409359877)) (node (lf 91276186993368266130636814) (lf 1130538758212337712) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5436399631) (lf 828752498772082724) (lf 5436399631) (lf 5436399631)) (lf 7584194641)) (node (node (lf 5167751181) (lf 7822284274044454305838) (lf 5167751181) (lf 5167751181)) (node (lf 9002839869819446395028) (lf 7305550239107557474312) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8191327264458147414166) (lf 1044931877553176624) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 139104664527069)) (node (node (lf 1237015) (lf 1130504670667014152) (lf 1237015) (lf 1237015)) (node (lf 4094074925) (lf 8560262102494514708488) (lf 4094074925) (lf 4094074925)) (lf 6376054815) (lf 3506479)) (node (node (lf 126456052433063) (lf 747682760361295894) (lf 126456052433063) (lf 126456052433063)) (node (lf 126457260597382) (lf 8560117990604973473806) (lf 126457260597382) (lf 126457260597382)) (lf 1108013067185733798) (lf 3195253))) (node (node (node (lf 7231862348606289805445) (lf 117661971955796) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288719405) (lf 1044942876092203076) (lf 3288719405) (lf 3288719405)) (node (lf 7584096337) (lf 8560262117887677497380) (lf 7584096337) (lf 7584096337)) (lf 16443662515)) (node (node (lf 385039) (lf 109963377180726) (lf 385039) (lf 385039)) (node (lf 101717107859607) (lf 7969732104954111623176) (lf 101717107859607) (lf 101717107859607)) (node (lf 123159866687700) (lf 8707755016679445807160) (lf 123159866687700) (lf 123159866687700)) (lf 8523751521)) (node (node (lf 963870386419851410) (lf 1130538755527983112) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362592287) (lf 6493992581253686394892) (lf 4362592287) (lf 4362592287)) (lf 876645) (lf 3162439)) (node (node (lf 3825508361) (lf 90170356006948) (lf 3825508361) (lf 3825508361)) (node (lf 44535120437257) (lf 6493992586751244533782) (lf 44535120437257) (lf 44535120437257)) (lf 15772246187) (lf 86871887822876))) (node (node (node (lf 11208351879) (lf 2080894) (lf 11208351879) (lf 11208351879)) (node (lf 105564995961004) (lf 138004279394384) (lf 105564995961004) (lf 105564995961004)) (node (lf 134704738771155) (lf 828753596270444582) (lf 134704738771155) (lf 134704738771155)) (lf 1135041811574325428)) (node (node (lf 5435940873) (lf 116561655005256) (lf 5435940873) (lf 5435940873)) (node (lf 3825655861) (lf 7305703361494888349704) (lf 3825655861) (lf 3825655861)) (node (lf 2056403) (lf 9002902928456405270596) (lf 2056403) (lf 2056403)) (lf 3514795)) (node (node (lf 8117414155484147122316) (lf 1062934733606715404) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17114325151) (lf 9076861010750892507148) (lf 17114325151) (lf 17114325151)) (lf 7315693637) (lf 3424599)) (node (node (lf 26941055082509) (lf 891803996086911014) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595131529) (lf 8707691947592964833302) (lf 128106595131529) (lf 128106595131529)) (lf 139104396091621) (lf 131951999451166))) (node (node (node (lf 1138699) (lf 9371729702649489375262) (lf 1138699) (lf 1138699)) (node (lf 64325255864341) (lf 138005084799086) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426915254343) (lf 9076861025044543668262) (lf 65426915254343) (lf 65426915254343)) (lf 135805189939383)) (node (node (lf 7748434236364146507923) (lf 139653010145376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548443) (lf 882780299124572168) (lf 1548443) (lf 1548443)) (node (lf 15101305037) (lf 1108013059601662032) (lf 15101305037) (lf 15101305037)) (lf 3522845)) (node (node (lf 1351717) (lf 1044920335231418382) (lf 1351717) (lf 1351717)) (node (lf 125907840344261) (lf 9002749776382260445198) (lf 125907840344261) (lf 125907840344261)) (lf 7449944167) (lf 3309923)) (node (node (lf 103915728511117) (lf 1130511270421233712) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344237589254090412032012) (lf 9002758795676143108132) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 7584210991) (lf 105564793733166)))) (node (node (node (node (lf 4630683653) (lf 1572928) (lf 4630683653) (lf 4630683653)) (node (lf 105015240155303) (lf 101165472284728) (lf 105015240155303) (lf 105015240155303)) (node (lf 12322920488879407054862) (lf 891802891542118436) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 7583965233)) (node (node (lf 112711552835723) (lf 8855355985369596788782) (lf 112711552835723) (lf 112711552835723)) (node (lf 31339772796967) (lf 6789077433839769534472) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798001593970114710) (lf 8560262124484747264048) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1139548160517701820)) (node (node (lf 10256777031044682629126) (lf 1130512367248523272) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8389107757) (lf 9076842994153359736840) (lf 8389107757) (lf 8389107757)) (lf 15101321431) (lf 3424567)) (node (node (lf 3825524773) (lf 1130512368188047382) (lf 3825524773) (lf 3825524773)) (node (lf 44535120453701) (lf 7305793436785970806798) (lf 44535120453701) (lf 44535120453701)) (lf 13282160193960349040712) (lf 3228023))) (node (node (node (lf 4764803079) (lf 139652204838996) (lf 4764803079) (lf 4764803079)) (node (lf 401455) (lf 138001997496390) (lf 401455) (lf 401455)) (node (lf 16309215443) (lf 9003056033251550101540) (lf 16309215443) (lf 16309215443)) (lf 2007157)) (node (node (lf 96217938911371) (lf 138550679928886) (lf 96217938911371) (lf 96217938911371)) (node (lf 135801968418983) (lf 9002749773083725561864) (lf 135801968418983) (lf 135801968418983)) (node (lf 761939) (lf 1062950674377605176) (lf 761939) (lf 761939)) (lf 8389533761)) (node (node (lf 253979) (lf 738675560435449868) (lf 253979) (lf 253979)) (node (lf 4228243487) (lf 8560036924712169029644) (lf 4228243487) (lf 4228243487)) (lf 1892581) (lf 3293511)) (node (node (lf 7046897713) (lf 1044925283906158628) (lf 7046897713) (lf 7046897713)) (node (lf 57730333810761) (lf 6789149499130388987926) (lf 57730333810761) (lf 57730333810761)) (lf 62129722466349) (lf 100066027552796))) (node (node (node (lf 13356032135) (lf 9298023790048298139676) (lf 13356032135) (lf 13356032135)) (node (lf 131954281685164) (lf 138005084799056) (lf 131954281685164) (lf 131954281685164)) (node (lf 134704738771093) (lf 9002839861568947552294) (lf 134704738771093) (lf 134704738771093)) (lf 69826975031351)) (node (node (lf 5436219405) (lf 9298113888429124780108) (lf 5436219405) (lf 5436219405)) (node (lf 105565532897460) (lf 8707655911099364409352) (lf 105565532897460) (lf 105565532897460)) (node (lf 9224371956932425629850) (lf 8560262135479863541828) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3490065)) (node (node (lf 10671546511) (lf 698140415144149006) (lf 10671546511) (lf 10671546511)) (node (lf 12953575601) (lf 6789077437138304417806) (lf 12953575601) (lf 12953575601)) (lf 6778560549) (lf 3277145)) (node (node (lf 90671650296583557193433100) (lf 972868789379727398) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1044945627757707400) (lf 8560181045397803286550) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 139104396091565) (lf 95669054717996))) (node (node (node (lf 9597722763) (lf 116558836432926) (lf 9597722763) (lf 9597722763)) (node (lf 101716973740181) (lf 6124949611188743929864) (lf 101716973740181) (lf 101716973740181)) (node (lf 103366625961301253300994070) (lf 8560118009296671146032) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 1112522164304265398)) (node (node (lf 10182981046450943836164) (lf 698134917183275016) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1564827) (lf 9002893888271801679880) (lf 1564827) (lf 1564827)) (node (lf 16980353237) (lf 1062977062791118952) (lf 16980353237) (lf 16980353237)) (lf 3473695)) (node (node (lf 125905692565637) (lf 137998239645710) (lf 125905692565637) (lf 125905692565637)) (node (lf 1026932878649892996) (lf 7305658328797149446158) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 7986864231) (lf 3178861)) (node (node (lf 130303739076749) (lf 138000521101360) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871693) (lf 792723699739787300) (lf 130305886871693) (lf 130305886871693)) (lf 62129856946281) (lf 138550143057966))))))
set_option maxRecDepth 524288 in
private def p23395 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x306a70dce1b17d902ee08e800502b201dc05d80cd16dd386e2c7819a9c33005400c8017175e306c22e85651c270f4c1c04e0d8b6230c26d0c14f00563682632c58508ee0e22056c0ad185e00e47068ab500a6013c0288c1f177631947098e17873a01d270ac6310ccd384e03a83d5185611e41c4873f0ed61df4708c6110b3d383e1ea80749c1b26ec4db81c3038206bc7068c0e9c0f0fa42dc40ad815a381c6078ab5137626dc0e081af1c1b2ffc5f6836700ae2dbc06782e3167a063c15882ad04ae382e0fb81e9061d381e0e18ab4815b306c056801f003a2ebc7038b3c9c13001c007845f051a044a703c05117da014c60f83a3009a2dbc6328039000e003c006814f0156043c1f7844706da1cd43b58709016e06340d681a9053a303c5ff811986ce0b8a056cc1b00a6307c1d1804d16de01445f6804f177631946178039035a06a46078bff023202b459e4e058ed61c220aac4cf0811046603c83f506e21cd4396876b0f521c243648737000a0e2408c80b7031902b61b3805117da306c0298c1f0746013c5dd8c65007202b461a82a91bd21cfc3b587090efa06342cf820d0bfa0972056c0530b3201d41ed8367009a013c60d8c2f000e00344dd89b705ca0b8c13182b51c0a05d40b9815502a6059418784cf03d210240564e0580a6307c1d1805118ca01340278007001a26ec4db853102ca18440b7859f02a61dec18787ab03d21cbc05683ef06e1380e0fd80ad07de101460d801906e13806003800d0a9e30bc2a981fb1836101405644858912121426f4dff857630d26fec5490c9d37ee2ad844b06e537e66df8b6e893b0f2c6d7449b8936133424e4df780be353a6fac44d06e537b66f48ded024137ce2b7845b1b6137c60a78dc09bdf0d9c0b74ded9bb61cf26f5c479104d37a62c28de788fa0e22167c59100a60e62166c2cd05f60b3a6f2c5630b51378e02080790009378632782670ca5377e00580070265377600381349bb71e343744dd987b201d214dc059072d0a5e14d82f3052d1d5e02f87569baf122c1c9479d8a7a19843ba87ab0f391aae26484c306a21aaa09dc02300d6003405641378276003c09b42db85b620125a3c02d0301195e5a28b430c0e2d1a329c6570a86194a6eac2f905e21ab2388c7930e21374e2b981889ba301fc0544dcf8c6619426e6c2b5055e0c3a6e5c34d058d3726078813498cb15ec2be8c649b8f03c40894dc580fe02b2340c6330ca919f633e85470d01370e64c8c9b0bfe325a426c34710991e9e06381cb00fe082238fc7a70e3d370603f80aa8f2f1eac3cb4dbf80fe03126dec1cb002536ee02583889b73098c1874db78066043a6dac0f5090a11126bcc00f1af136ce1e183a9123d264e0e4822884e728c413989929b630f546d7c029070136b62a5868d0c72137a6d5c7a90d9136a63d487369b4f132c26e840a9b4b013c03646358d1a18d26d1c553076a0dc231ac63509bd1936326869c9b4303c40874d9f87ce138c1fb40b18a520d5c35640af815e00240584d9d8862039a33ac68b0a4a19d43554d9b8d520ae41184d99827e0cfc05e815c9b2f1484369484d8392093c11746d38d160d2c356448189021b4c37e484b91e61ac44264847908e212c35f881a8d3f140c34f4d958d121a7434f86330ad2152a088c111001604526c9c0270ae23646145818680eb01d400380729abf013c03946cf800a1b3c36640018002357a6c7c3550d5d36362b2837a9b170adc0cd4d8986a21aa26c3c5950331361635285fa9b07122c1cc4d818b1e06626bfc5630b4935f60af8d7b826a35e600880c49aef05cc27d816e9aeb098c1644d7182be35c40614d738066044a6b8c01102691abe34586ae9adf00d40094d6d8876137a6b5c7ab0dc11e1e3d487868da31b443cc497d92fe25f426f4d698ae600d41bf4d678ed61cd26b2c6cf07361d6c23784a89ac718cc33f4d618b1a0e5a6aac15f1aa9022e0a3808a843f087c10d830e9abf12a438e83728ebf1e343af4d5d810e0312456c2771159356e2ca822a9ab3066c2c7859507c135261a383688df3352437c4d578daa1bfa6aac0c5002204ca6a9c5251aa31a2c3564d4f8b2a0e5a6a6c5930335352e3e981690f8135263d9876c9a8f07241174d458b220e6a6a1c16b02da1eda6a0c595073534c669887dc8e9b1ecc3a64d3f86e21d542e147838f421e0a69ec6330c9d34ee27b840a8f6b1e843da4d3989f20cbc69bc6890d3d34d63d5872e8eaf16540cd47558f061e84398474f8f661d5236ac6d50e9d1c3e3d6870e8da71b4c3ab4d338fba208c698c1670f9934be1928d248e3b1cbc3d5875a8de31c743d386f09a1b14f4686872c8d531a2c3544d2d8e5e1eac3bd4d2b8286051c06245ad839208aa2d5c5ab0a7e16b23d7c6f50f5d34a61688d27860608ca692c1c9040d348e1f584de9a431a2419985e90d41347e00480c49a3b015406247298daa1b7407346ef8e521b7e3d686ee8daf1b5c36f471b8f5a1c6a68dc31f09e6342a68cc27d1a29345e1318d1583920cac1874773827a13cc0a547198ade0e02065c7a90e090326064800d01951b6636c87188d971b2c3b9853c8e2b1e4c38a4d1381e2004a688c04d0189343e3d986f88e031dc43804d0d8f521dca37ac6d70de9342e09e8093029a039c684c6ef0f5a1b6a683c3e908113416214842111c1) (ReplayFast.packedGroup 6 0x1e84702c0ef089a1d8e09084a90dd61c943b14803975e303c619829704ee200a6ffc46f08ee37fc09c40919856019455a8c1f1776012423c8e050b120e2439c87ab0e5e1b34370806b002a00940118baf167a03bc226800501fe02441b74e05983e30ac5dd8479185a2fb42c7819b0572126c4204d599c0a06323d3c58b0b491e865d7879f804a01aa3c5c02300d517ee1eb8e3c8a6f007c22680ef06e6048439685358f521b92032cc2d0f4e1634032854d0a7214d429b80630b5238fc2d283cd183617f42ab8c2f1c82188461a8c3117fe069c11f86a517da17ec6ac878b053a1e843cf86629c9306ac5f64e3b805e394a22fc45d08be392460d4e07851a117c32a47a79c0e2fb40d58c0f183e1e9c5ff80651c7630ac70687a717fe0d9c01f80650a6a390461785551866390c5dd847907121cf43c686e905c60a7409080ef175e0a341724e4385760b8a71dc1ab181e1534706858b1c8216a461783d30aae306a706c3670f1e0b8a703cc1f0f4e39445ff47a7807e06f40d380d501b6303c5f68b6f167a163c6c5819b17760ae472a8c348ccb0a1413f830e8b0f1a9433242bd96de033c59e421b8e5e11343d5875b09590196032806704362cf406d8e5717fe2fb40d58c0f06ce0af42c68e3f1c76306c61582e3053a381c61a85870f4e08340c68c310e0e38343d585a50e5e18841b883f5185d1e9e12e8621185e0fd41b887550f4d381e0d58c0f1c821a04617873507ea1dac3c287090f4e08340c6858318611e9e12e82570bfa075461887918b62171a15ec21b167a036c5ff8e5717da06ac6078367019e2dbc0328c1f05c60af43c7cc3518623624317c6a510ad0af60d58c0f1c820ad461782bd186216c4106858b0b120d9c4dd89b7053a0634383870b0f561c943ba87410f2218bc1c4846f0cf21a8c2fd82e50bfa345c12f42bd86ce095c3d3832b05c9086e033806504362fb40d581a7181e2ffc15e878f1c0d38362b18561186630bc3188dfb1a1b16c46864e079c7630ac5f68c350b0e38fc60d836705c60a747038b6f1c1a08340c687070f561cbc1b984471bf611346198baf029e0a340884e3b8b1a39746184e0d986a362461886a5042a229a703c07f17da30d42c38e3f1836163414e8e0d041a063461887071cba1eac7278c2a9b07053c055478f857a38fc60d858d04362fb40d38bff0356303c03289bb136e39046c18c2f18561a0439a876b0eee1c243c78e0716de0d9c712825f05c6389e15782b51c1538962fe8c310b0608542d8862f031a17ec14e86a30cf5381e1b38e0d041a30c42c1818d1bf30a7417142bd8436019460f8bed034e2ffc0d58c0f06ce16244dd89b705ca0b8c131829d057a30d46fc82b31c16095c12f820d0bfa18840c68c2f18621c2c35285b10e4a1e442fd4df9986a0a745dd82d108fa37a41a7873d02de1e340a786e9175e0d8e0778120857b06ac60782e3053a0b941318589034e2ffc4dd89b70b16390415a8c2f1c16095c106818d0e0e1c2c3d587250eea1d0431783891bf23892143c271050a0a1c5d78c3308a203bc081421b80ce26ec4db858f0332066c106834d06c62ffc10d8c311ca238fc60d8e5d1856381c61a857f1c4e0af418781f706ca054c12f80af0bfa18841f78c2f06e216c435287351c7617ea713cc350afe0a744dd89b7177611ec71382ad061e07dc0a980af07de0dc435287351c861992713cbbb186a11ec14e82cb04c609ac72f87350e5e1dac3d587a30eb6199c25486311c4d397e6fd83731c4f30cc2238e269c0f30c42c781990436066c4dd89b71c820afc61781f706ca054c2d8825f015e17f41f783710e6a1dac3c285c30d2630cc2b186331c0e152a72ec3cd1b0637941cc85a9186a30cc23785610afe18c461785b10d4a1e72728c58f033219a67118c1e86c7163c0cd829d03320d3403289bb136e06f412580d5181e2dbc6c582b9055a01fc1128bbb186a0c3c1b18e55183e3974615866908f61cb43d486e5024203b40778e51002539761e688149cab163c0cd829d1caa11f439e878d0dd2048c0ac8dbe9cb7053c0b74e5982be031272bc0db019e2ffc5b78df184423602334c58d185637c43344d7b871211bc6bd4e559bd22eec0af8dbe9ca710141bf440388060ff426f4e5180562eba6f8c01901b62cf41b8837307de11346f88bae9b07162c1e68d829be300ac06a8df116dd393e397837106e60fbc2268baf029e00ac05541eb843a07ac04281d29c9b0a7408c4e4b87a6116c32a8d8d0c9e0cbc34f4e498ab630ca723c03f18c90afe15f82c1061d39163d587750a79390e3b587a29c8315842c585a50c422ffc0de81a7181e38d45f646d18da21cd23cdc7a90f3538fe2c683c91c7b15942d44dc78066371a71dc76b0f1d38a63188c3313760f4c22d8e290c9e3634143869e9bf326ec61880b1083637e2706c07f018d34fe2d285a90bfa0f4c6188c1b0d2616c41fa8d3e8c5f18bc706853c9c732cf4015814f021d38de2b085a49c6b0ae40cd4e3380320dca718c29d03351a0600c83731bf611343408c33051a2eba717c6df0df538b60e8830e8cd3306c1e483968ccb19a429d86649c5700646fd468180320dcc6fd84471866158c3404e298c5e18c46198e278ac61952712c46f0cf1388e1108e219862106c5b74e138066384a70fc58f1b153876223845d06e6)) (q (ReplayFast.packedGroup 6 0x2fb40e18c0f08be2ffc15e866997760adc02d866903290af655a8065183e15ec1d8827f08de0e2439c87ab0e5e06bc5f680ef1ae602b60038057015a0af26b9c065183e15ec55a83b104fe11bc1c4873d0f1a1ba4090829d035e2fb422f8e0517fd09fe0328ab5183e06bc5f681c3181e117c5ff827f056e016c702427f80ca2ad460f83b10b322eec13f8e02904f0ae4171427f80ca2eec7068baf156a070c6078e19001e307c0d78bed08be2ffc4dd89b7104e11746b9827f050a087c7098e1d857237b62c98196904f2ad40328bbb183e0ec42cc83df104e37b423e8c349c3338645dd4e039c0630aa70dc19b03320ab410f4115850a054408a4e19956a01940e18c0f183e06bc5f688b91c2730d423e88409c1b307c7068e131bda30d2709c065156a06bc5f6805716de001c1d88de90e721eac067872f015a2cf26f6c065156a06bc5f681c3181e117c5ff89bb136e37b2706cab501de019460f83b1035e2fb40e18c0f08be2ffc45c8c351bd211f439e878d0dd2048414e8e059c4606526ebc5911bad37d62a98df48ddf1bbc1ad4e0387c637aa700c63509be03d42224dff83f6097a0f5c5b503d537ee197830e9bdb0ae42c9867f032e18ec10f836105c5360e3028c30815b117c5ff8ab500ca00347008e03015935ee0d68bec9ab311e41c4445f88be2ad2616c2b90ead236e1e38396807b00f401d8bed1776236615b875691af01641cd48b98b2638d23c4c1f1061d160e02f8d408aab1a4c47c445f83820196616845f0b1a01941ce85550f122ad22aac555185a117c2c68065073a379471f85a91866306c2a68561077630bc6188c2b0b0616c46eb8c350c621a9445c879c892701742498398917311bc1c94555985a117c2c68065073a15545f648b789fa119a3c4c053072d1c1e1ce83968aab017c1cb445f88be2ad470b806488bf307c0328c2d075e0e946158c1b08be163c5f681ab181e155438347818f561e022adc55b08a219122aacc2d00ca0e742d58c310c4230bc2d88581137615942d485470b16392c61a8c330d4a38a42aa83870f391dde0ed855707ea1e42383c1a717fd0ad62b282b482c32ebc0b08c0e88bf307c6168065074a306c2b2845e8d03057c09a45fb801239622e2cc1b005201b222fc39d0b510ad622e8e1282c30a5c619827710090196616806502c2117c02c8b6f00a62ad402e8bbb00be2fb42c680390b8a30ac0d38bff1c7e306c2fd838d056a30d4154847b18621a9445c8d8911e10ad615a8621185e155c34087350e5e1eac3b587070f121ddc71242b5937626dc2d285430cfe033c15782b5167a382c3c7c36704bd17ee4dd85a91bca15846198c2f0d26112c46c88d709fe1a622e2c58d079a30c46eb8c3505521a9445b8d8911b5117e02f8bed00a62ad40d58c0e82c3019401c8c2d183e058422f804f00a201345dd8bed16de16242e28dd9185611e41c4873f0ed61c241b382e3053a063410a8c308b8b01445f6804d16de2ffc1078039009e2eec2c48007001a3764615847907121ce439f87ab0ed61cbc3708709031a0a7415482e1186a09c42c585fb1836040c5d7828d186637ec225855b003a0db459e83ef1b05040e077844d003e040a22fcc2d08be01922c2c5450b49117e2c2845f17da2ad40b081a717fe0d9c1718e430f1d161622f80611776307c5f6858902c200e42e28c2b08f20e2439f873d0ed61e3438486e91ab22ffc1b382e3053a06342c281229ab3069c55a4d3f853a389c16e818d041a095a2e2c45f17da2ad40b085c5034e38345ff45c58072307c0b08ab508be2fb45dd80610b1226ec4db8d3f07121ce439e87ab0f1a1e0437481a717fe0d9c17282e3053a0ad415781211af603bc12b825d175e07542fe86211c1230c46178c330b62155434985c49a7f058455a845f17da386403089bb136e11bc0d38bff06ce0b9417182b5055e35ec12e8621185e26dc4dd816105c6095c7138b3d055e0b942c580c91ab202c47048679186615542a18d3e9af7030410e816f065a0c3a6acc58b04ae032419580b105321ab631986788b0b0834234c1590191117e55a816100ae2dbc06a8bff06ce0b8c15c878e82c3307c0b0805117da1624607804f17760a840268b6f00723764615847907121cfc39e876b0f1a1c24374818d0166048a0b0cc0f156a39240b08c1e8587117c70e416180ae3882048c47d054637b2039c55b08a20dca032cc2d00ca2ad42368065156a30b460f81611bb201cc0358c2b07ae002c00a80250046306c5d78b3d089a024470f8dff17da012c2c48d5907122ffc39c873f0f561dac39787a306de0dcc1fa85390a9a30bc31085a50b1630c461a86a50cc102460328ab5185a058403983d7183637640484161983e26ec6078e05177601cc03583d907ae002c0128c2b18362ebc226858517da012c2c48e4f08de11dc09c8135186a11a4161858b0c6619e40b086ac9ab3162402580090016008c59e80d116de057c06181331af6083414e8d590e7d3816024807300d6386c1ec83d7004a30ac60d8baf08f23812727c389115b1cdc3d48759095111a66158c1b175e11346078c33052e11a445645858b1e066c14e82c5186a161423b87609c370a741508e1a88db16341e8839688d311a4262846c8ec3113400f84a90eb61d843d5876b0e5e1e8c1b985390ccd3906012806c8f43) (q (ReplayFast.packedGroup 6 0xe741e58761183501c6002803d00a2023c3ab829d096230d45dd847b00e20e741e587a11835001601e8bbb17da0b3c0028baf004a011c047807780a601aa002c047011e00f40a883cb18360e743308c2b00ca15f44dc89b501de113434b801f0e6a1cb439787330ed61ea43d5878d0e121b24372875b0dc6001408180ff00ee2dbc03e807b0186063405c811c81870c6415282a705de1c8c3958769095212b423a847309ce130203bc047011e00f40a883cb183603bc00f80650cc230ac1ce86970e5a1ea4364800500ee1b9439a876b0e12014c2be86cf031a0474106815901851b3e023808f007a05441e58c1b0cc230ac032839d0d2e1ccc3c686e3020609c414e86cf03522ffa367c36705bd1b362ff859e82a300f4023808f00a605441548c350a6f16441cb4151808e19846158071811e054401e805300ca39040388baf0052306c2a983b90a6d198601e80470cc1198e03a803c82a3054401e445f80a601b2167c45f17d900560328c0f002a35ea0a8c46f08f60b3c61a4015807a023c0298015183600a41e58070802b05440478595007a014c0cc82210cc630ac5b78bbb007a01ac01e8065002a00940118baf167a03bc6fa8de31b561cb234bc01f1be919a600880a88cc700f4330c08f0cbb0f3c03a45f380d600a41ed45c58ad638ea2c3c25d1a2a097a29ec25d04be14e61a68d168963014445c44898e4a1c2a22fc48900c9023e047845f183d12260d68c0e88d30fac207445f807a0094035804d1c410586012837281770ab4187408f80ca307c05d83ad094205845f6808f175e15ec2cc882907b6117c5dd847907121cf43c681a90dd22ffc726836288bf00f40148373809e01aa05dc03d1c2e02ea1b0c04d00d90b0e026811980d6002406340bb811e30ac0b08bed175e307c08c8bbb017601940d48bff01de15ec1c4873d0f1a1ba47268120817700f4615882907aa306c00f80650aa603bc2bd89bb08fa30d4161829d057a01942bd803d0ef61de43d587a90d9a1b943828005023a063405c820d017601345b742c388de203c33e811b01621f6208ccc1f175e023c01e80650af604646198551058a306c00f845106e61cb43d48737071211bc143829d05760b0c61a42c580520f546d242c38c6215442bd801f08a20dcc39a876b0efa1e643d1859f0c861ac4331411980ca00f46f98c1b0aa6307c2bd808f02c22fb408c82bd8b3e360c0324287809e0a1a08cc06503522ffc2bd87790f521c1439b838908de046414e818d041a00f40278d71016e2dba0b0c08f00ca307c2bd803d00a222e461a816118560eb423b8c650e7e1dac3be87a3007a014445c8c3500ca30c430286a50b3e14e43304161807a014460f806502c20e741d185c482c3023c5d78c1f007a014445c8c3500ca15ec15e8bbb01de11f46f487390e7e1cf43d5876b0f1a1dd43be86e902420a740ca8c31058a30c461a82c302c2210215ec03d00a222e461a80650af60adc0ca8c31057a11bc24483891b1e1ce439f87ab0ed61dd43be82c3058b30cc2a886050b3d0b0e01e80650af637cc4078857183619742a9853d0be6167a15ec03d050f04e4005806a82c314946c7408f983e023c6158c0f00ca35ec03283ad175e15ec01e805102c230d42c98287177611e41c4873d0f1a1ba47188362850f2ebc0b08c35007a014407d416180ca0eb423b8c650e6e1ea43ac84a9089a306c01e8029007a054e028806a811f023c60780651af6019401e8c1f0746306c014839d01230144038408f81222eec0478c1e81f70b146a6408f807a013c5d7815318361e2c59e801f00ca154c2bd89b7050e2ffc03a82bd08de12c41c4816110761ce43d5872f0d9a0dc41fa808f012a025c61780050f921fb42b480fb03f220140ab82910d2e378215ec03d009e01ac005813502be3882143c065037e303a13fc04f1af9054e01e8df307aa200a048cc0f175e307c01e80ef012230d413f8bed00a2054c0a8427f835a01920a9cc1f0b26388c0cc4151981e0194091c1bf17fd02b668f806a80cf1b3c39c403d80ca2ad40e18c0f00ce00fc01e8c1e80cf019455a81af17da070c607845f17fe16644dd89b700ce236402f85950eae2eec45c8e1b053a30d40568c2b078a11ec0918baf02a200cc1f2839682a30a140a88115021a111c076876282472ad403281c3181e06bc5f6806700be22e461a80ad185623645dd847b18621d5c14e83630dd61c943d28586815b117c5ff8065156a06bc5f6806700be16540e18c0f136e26ec70d8361015a0a1417240ad975e2ad403281c3181e06bc5f6806711b22eec22f8bff00be16540cc822116de26dc4dd8e1b06c21d5c14e81230f5602b446d8c1a824703bc373811d019e05640b78153167902b60328ab5002e070c607845f17fe26dc4dd81af17da017c2ca8e1b06c223645dd86e1050e0b92033c06700ca307c2bd8ab5076209fc23783890e721eac39780ad00ca2ad460f81af17da070c607845f17fe22e424d82b71c09019e0328ab5035e2fb40e18c0f08be2ffc3348065183e15ec55a83b104fe11bc1c487390f561cbc0568ab500ce2ad403282bd175e307c2bd83b104fe11bc1c4873d0f1a1ba439c87ab0e5e06bc5f6845f17fe0b0c6b980ed02462dbc0678e38824711bc1108195053a11a409140ad80ca2ad40d780ad17d90af655a8065035e) (ReplayFast.packedGroup 6 0xa240c347ab80ba35822afc55f06e11e8e1f4811c8b4f16342d3477984c60b2a10fc15f00aa36fa08cc1191642087c3d58d010f462d5c0168c43034206cc63b8ca700ca1de45d347ad8b1a0f342d447ab800e002408c8b21035e07040dd8c77194e310c0168b5702322c840678ba70442031a10fc21f0f462d5a3d4c58f0b511e8e08c8b2101ba33ea10fc1191642087c62181a118ee06cc65381bb0f4634023d2c52b02e91e8e0328ba702322c843bcc0d719f5087e08c8b210f46333410f8c77035e069c3bc47a382322c840de81c30ef3329c68081f30ec9087e6818119164229d4539821f194e0704680877900be015c676841b174d087e0fe81f3030a2d1c29f854104fa386c10f800d032e074c158830e83fb0a0c0fe47a1804e06123ccc571030d1e4e02884128f1b098c1a682ca8eeb0cac69247658ace06120fec1fd030104663ba8ced00a604643b247758f1a1dd45d3478d82322d5c3bec0230d290e2623c83a7071101b6013806c8233046465380df19f51de62c785670eef066c0cc81870a720612236c573030d04666818119174e106467d407983e60612033c05308d9006e07780790036019c3b14775882e33ea08cc04d00d6046463b8075004e310c0d18d0107a233b467d84151a050466026822102311dc602684128ed7004408947658f162d5a209c02700d5103620684c708251a9e2f086268a5b0d3c1654015802a014429686a71a822db2353c6a700011d8e0248d588e8311e45dc473b868a0da2382c61d0ec51b1e13182908ccf164c0cc452d802a014429680008c3f07442a5452d9a821c12244c47b0ccd0aa63bd859e808734b42cf401580ea010c3b28b6516ce1dac3b2804316ce000406f8b25054a2d6c5b280750ee22db42c48015073a187c23c83890e761d043da8489047e092c0c6829d05522de433e86a30a5a1b1a3b5cb7107b21daa3b8cb6707a21dae0d48b728ecb010c000870500a61e2c37147638c0e301a3a4c47917691c8e1f88da2808701d4000804307a21c8c3538b6c8e67158c3d3472380ea010c1e88762885313dc299404380ea0e7400084290eca010c4b0896316ca2dcc5b88b6d0e460f5400a8b6b0aa61d243678b25054a1ccc5ad8779019636a40d68de916d22de41b382e31a7e0b923b3c351061d010e3b2842900ea00043b383db082e010a3b4c1490b9314ac0b84043873a308c5f58c190afa010c0d68553181a0d9c0698b3b0f161ccc3bd87790f0234d40658df9031a083412b825d03aa07ec2fe8c2507e217246d18693003e30a47048bac8ecf0f5420b8c208ecb10a403a839d000212841ed80290eca2d945b68723002a0dcc5ad847907121cf43af842b09551b8663284770dc11d9621487638e0a00023b0c4f901851cfe2a786130b3d1b8639e875f095510a600084290e7e2d92214c0750796014c1ce800108522dcc5b5857d0aa61e2c59286cf1a6a1dec370859e885301d41e780010852106461c442980ea0e74000876100a61e7c2144737851a118a214c4190e6e15f42a98bb10bf634d43bd859f0852086a3b0c0750796014c000878b01a62ce23a4cd350ef61cca10dc21b0bf51d1e0a781108e8b13dc204473f88322fd239bc41918791b3e00e86ce8e6b11741c047338c36167a397cc0108f6302a395c2f105a11c962b2837e8e4715f42c48c228e43162c2d4445f8052117a385c26501ed1c2626685328e0f09a407b46a18d42304c5f481a917f11c1620c8417184d1c0e23087188def014c1ca46eb8a5202e2374c3eb01151b9e4d889b309bd1b961a68d288dc703640698b368dc3181c5ba46dd8c3a183c61e46cf87e6368a364c6a716da106461346a7882e10545ba46a18d42300c0d28bf08d4306b40df8be6873316541cc469f8b1a0e6234ec3511b351a6e18e8d0a8d330ebc6f5469780aa355234ac04d00d519d630187768c9b1a2432646638842367a330cd431a95052e09e814a82bb04fc0ae463d8d0a1a520a6c13d0299056e09f815a8bf70ee434b45b98e561c0a260c72b0ded12a63b8874889271e4c3a344758f261b72153c7ad054d11ce3d68744857b1ecc15e42ef8ed21302167c76709810af63b284c0854f1c8417742a5809e1e2a105c3af1c8d0816344869e82cb146c6cc416180b6362a07bc14501ed055e346863c82a31a2c35341238282055a08ec68f0b710456344869c81f71a2434d40c38d121a6205cc14302c902c634486a0811f016c07d407d8b22124a03dc05b1c3d019602b8df0808b0d4433a40418d1602c201ec5031a410056022804b16c9001618182fd059100060028c1f011e00f4000804f008a2dbc2fd806a800b198c01e8005007a0f3c615801517da165403283cb18360e74000804f175e113434b8d650e5d005600a80650afa00f41e58c1b0aa60f3c615839d175e1a5c39a876b0efa0af200ac03d000b0584000c0650002303c01e8005177600540208b6f0092307c2ca812300a208840cc4015800200f40028051011e00542ca870680e3081417a820a800300f40028051000230ac03d8071011d01ee01e8001185600140288bbb0092307c038c595079e0e5a000c065177601c40208b6f000a00f40288049183e16540cc89bb136e1d5c15682b1044a0c3c14e84b1186a11ec1cb839d079601ec60d8baf0aa600040128447022901ee0328579007a)))) (q (q (ReplayFast.packedGroup 6 0x291c20a8a6c928b240c4a940cd844203324a0c07b0b1e134c26c805f11720e5c1cd83cd093124666c881870512119a481c41914d923fe28e815c819b051c0a180570199234e0268d2a912b134c17f8d50911f27f420a89f890f7106420b8a4a90c3017c6c34825904a218406780d31241218647f80d7129d2096481893901ba25ca3b1c141028605ba39cc739139607044f14739834e06bc503469f8282050c0b8436b86d61a7c39c80d101aa23fa39cc69f06d604cc39c88ff1272015c0d389408e731a7c1b580df01b6248234fc36b0266013434f893901be25ca34fc0d101b2253a1b5c133128a0dac4b480d313f917ee4e5899905fe0c140a189f1058e0a8443d80b311290dae026869e826717ec0998d2b06d6036449c436b86d617ea34cc145028e1a6239bc53302e11a6601480128bf7253c09980d11a5625ca1b5c0df02650d8e0d981bd135507662c785a483af06d4484413382660bdc0a082ff02860da40b7413383ae281c0a2814303b204cc15b89cb06d63192086c1450282132c26c810f0e6e04320eccc6503b2075c503894506c6272c1b5c1a3035e269c013891086c70d8c4fc85950942134c26c88b909320e6a1b1c9990942281c0a084d309b20e142bd83ad08f21d8c24b87391a6a0d8c48886990f8a0f841bc809510590d8e014802513ea17ec4c341d983ae281c4a2814318ca0dac4fc857b06c62444014802713ea269c1d181b9034627c44e589fd09621b3c0ec8a150e5a26646d480491bcd0dae4a2836b0d3f0d8c488436b98ca28040eb8a07004e0f3c4d381a31a9e272a105c9a70346272a0ebc145028e004c0eb820a86c703744fe41dd8d4a234a0ebc1d703ba0d8c50083d913ea15844a289fd1b4e0fcc3d689f9073e20921b1c9f5004e00944c382f7061208044a2814109961364250844d08ca27f46d383f30fce024c43041dd83ae158401a80290066269c48881dd130d082e4fe891101ba25120eec4d309b206dc0d089f1139622e403d858f033628544cc829d00760774500849908f60d8c6ed873d041627e41e4869e83bb0f4c2d441d786120bdc1038c6503ae282c4a2836b13ea00d401489a7122207740dd81a1140e272c2b283d30f5107760148911140200d44d381dd09a613640dd81b70342281c4f889cb117201ec50a8499111e26621b5c1d7128a282c26e84cb06d60fd420889190282024c3e14919899613741b5841103ae251450582f70612081c48c41d783ae255c69580d112f5254e695897a927f06cc4df488f88f61fa23c2c7851ace0dc2442c92f004e27120ebc30905fe075c695822e83b30adc6ef41d783b2075c44289091a2e07040cc858f137d22160eb81d91a2e06cc0da81990b1e24a2107c03b06c5075e0ec81d7127e06d40ce89531b0225020ebc4cb09ba3194014841105ee0c2410381d9041e075c014895b135e0fd44428211111e268a4adc029036a06744ad83f5146e36044e9495b847e2212107c9c5036a0674107491987ea1f9a0eccc65004e07644ad80db125d083e4f48d8114d1076626584dd028e05146b7841118ca009c17b8309040e076447f81a7128206642c781c112a507660a3814303b607641fa8885111e0334107488f910a134c17f81990b261abc2fc888e83b324640d389d30332163c0e08a3683af075c0ec895683af075c0ed89c2841f25f4109820f13d125f626e84d3099613644b2821112f934860d089109a3f344c1eb8d179a2e06740d9890c9a2f268c0d389089a27344c0da81a91345344e4df819d13c531960a28147002507660ec893e8c9b13fc197864c915b11dc4568c649a17165402f87769a070a2c0c14d018132053267dc5cd0bb2152a676c42109c602640a68b5b194d3336093812d002512f624d849f087612f2653c4e307f131de2eb85cb0a95310e324864b0a9530f62a3853f0ca930ee1f283dd0b1a0e6a075c24300d203aa61cc56f0e060e0461ac0a30245079e26a84cf0931078e0f382e703c530ce18e8093029930c666d8b0f074a338a617c39f076e2b92615c33502292ffe2838bfe97e70c4411c8c2a84632aec61d81af17e508b611882fd045930ae0e381e4985310e415e4005800a08aa613c521184b0d546a84c2189f234da60fc3291a6d306e02b819480fb01f41cc82c89833149436946d98ada061210cc2190db2107a4dcc569137217ba380c70104311c5e2b681828e031c0438b4c0f8ae215b40584bff866a34da1fcc3e707f12fd60c78dca97db176c2e7854a97770d446a84b6f86662dba5dcc4cf081d2ed62b5838097631354207471f89f2045237ec71f0df92dbe27c8b6e975f015c1174bad8342313a3a9c4c10ea52e9e1008b798ada061a5bac3e7083d2dc602b801296df177c69b4b6d9aae107a5b5c59107251d4632f88ee88af115c26f41978b1e065a36cc6d90ea12d6e24986f296af0fb426f4b3d89260fe259dc56703052ce602e83949643025c059823b02ba367455ac4750dfd29d602a8d1294e7195432782631bf526ee1ab85290d5d26e62a48654936f213c42a86b110ad26d62b980350309200e0168184890f15cc24346378062200a137c30f0c6e09ba3bbc573006a1dda4d9c02f06f91cd61e3873492c715cc01a838291b715242a08654851f00c41478798890f00d41c04483890e120c26f470380661c0a401c5670f67) (q (ReplayFast.packedGroup 6 0x251420749ab805e0f924d1c61f061d26860168764933b00b46e8499b80ae22e24ccc0570335099e133830e932f02cc0ae49958a8614fc33f4989861e07342a54961865625821c1c02f0705261e00881388c7318e42a5498587ca0f6c029839a92f701440ca497783920cac0eb8d19040125b6053817492d302d428d815c92cb01040b949618406257e13e830e9293042c09149418cda152a49fc09707f310941fc49098b82242249ac1cd0f4524be28b815c92530cc40538206924b0d3c1874079805a01e248ec11b0a2e056a48ac4d5081124462798c32921b01c410481c904b9242604b81e4895312a4389452d84c614b2483c1c90405240e19f8b208e730f1439c488f863a33b210dc3b9043520de2b788368d9b15dc36643898842329a024c04907111a0602a8680901b0c74447455f86422032010c0210abd23c62b88d0280e70eec715401f803e01ca39ac0330e6907f601681fc91d70ca461048d58a0e30aa1ccc05f0731234e01a8dd2911f13c468046ef89e21bbc68048858a420d44357487b8622091c1ad483786f6141461c46eb89e21baa240c48102b503a60ae8ab501d113a61f384e905dd2096115822f00fe2dc2406c4f302991eb62f482048f3b14ac0b946eb812a0532200c3550d510bae1ab86ea853f0a7c10b42e987f6100426f42cf85d60ba416747398aa6010c71546cd8a9e1b3239bc7370e7207040d78b7a8e732e2c0d38b828e6f2a3c54881a915351b9e547819d151916be5b38b7b03422a422d3c145028e134a2c2c48b0cf91576003839689b3015c6df44d3805a004a17fc4d305fe1aba0ebc9030b4e0d8c0eb873909b2011c099805f06c6075c26c804702661ce402b855d038225dc521841714a915761b181d70e721364023813300ae26ba26cc4d9140e06ec4d344d9838224fa0ebc36300360dac4888929008e075a1b1c36306d6011e016804686c7158400d84d305fe1cdc1b18911121206c448a807b125e16bc6a8892109b21eb420a891c89b324d448384d309b212642c2892486c7006c39b855d134e0d8c03d89950ac2134c17f84d90b5e27146a889c90dce1eb424c858513791b9e00089c509ba134c26584d9082a1b9a2aec1b7036627c42ae85af86120bfc70e8baf1171157617f84d31aa2283c03d89990b1e158418284d9142a2504406857f0d4a27e4509815708fa18c42ae879d0b5e152a406ca1500f626642c784d309b23794507880d079a280424c858588f61612406c88f141d1cde68b89cb1a42269a2d3c0911205161635288f0821b00d44be40cd91d617d4474409180361374265895b012215b44be81f5005a00d4205858503fe033408645858c4216142d341ff83fe24a448681ad12290436048897d005a006c412409192b6006c2fd8091122a043436889288123006c4ad85fb01221b4440640918036256c2fd80910da3158431081d88bf720dc484890d033e2452150c737054224a22adc6d10ab507fe0ff85fa906f20dc0db81ab134520de4e781a11355203651381bb135502460e180908e6f1cdc4f181a1137d1cde0d781bb134517ee51381af139d0a8648681a3121107fe0e181ab13c504360dc81c31211024649481b7137d011e2b681ff0309006e00d804f028a050426984cb028604d403a8171096614ca00dc10d003600944af814109a6132c0a1807502e20f64299401b910a376439b810d028a051c00d804707ae0f4404880510025024626984d9092e043417f8305058e234c4bd81a50542067c04885fb08f220322fdc4dd09a6132c26c89f90d321b9a048ca010d3226f2023c10d0e6e006c048806f009a014c43d88d309a6136424b810d05fe0c240d2819f11aa08a441b804712d211e42fd48d58d3226c44b0841b1389234e4cb81a5033e266434c8994906f28040d289de808f275c0d289f88037011c048801b139d011e51189891336134c26584d907ae0f442328a19092e20dc50d401b9336011c511898909a61364037804d00a625b424b8a1b08f2162446985c5143e25241d3801a91a7288c4c484cb09b2119450c844d0742235239bc8d30282134c26581430e6d234e0038023026618841ec85aa910b04344b28985110a28b44698a1f083225b2442c02700c606e444288d3000210644b0498594d2234c52a841912ed2596086895f92be289c4b28699137e067c0a989e292cb04345138965140e06944f1495f821a257c4b28985139606b44f84985837e06a44e7496580a225924afc10d0d32257c0dc81a302a6273a4afc9ab035a054c4d1410d821a26140268053009e257c4ce841b134126164ad89658f1604ca34cc02712f9169e31085610bdd082e31085610b4d04360868023000e1d8c1b38132821b256c4c2869900d601340288053041625946ec811709a6136424b810d12f6067400a496580a601344d74699930a1a642b5811709a61364026805100a6261c1058721093e00544d7819d10f7276c43d8964935f27f443d89688417344c105498787ae347c105c20b140d26162b6897d030a07fc1b5497d83ea1b624bdc4d9099611942698117092e277c4eb89d3130a20de23c844d106d240e4818a5892e70094087495b828605046f7495786120bdc0a08147015602bc016820292a705140a3805f0025253e101894589ba05042658147015e02a401784089207240c4bd894500b2) (ReplayFast.packedGroup 6 0x33ea734cad90356312a6fec5691bfa17c2733c9c50a8e193a732c5630ace0a4a731c1a7038231ba730c5650701231e32f88c69cbf2a0c56980df15cd39761978c43016131366008c4d03422b6a594cb291cba06a40df8ac29cbb2ca456581a515d539660878d58956f3964564819d156d39660d981a717dd395e6b482968f4315b43d04459826e03da22bc45908ad262619589889cab338467783b11619394e2b5837a870715ac1c14e5185f60bc414c4e4f85e20a42726c05300d9392e37c815a92bf0a0c4af47678d16098c3b34e49932a34f2680ce491c9a392c0d181bb1a01393672481c3035a3402725caaf035e2fa2724ce491c96067c0db8d009c97316c0d08aea9c93304c5f881ab1571391e7238e49034606ec5644e49956e06bc5f74e47986e2c5c0d08c6e9c8715bc3274e419082128c41d4c7f86060bd414c4c4f98fe311462781c3158131fe63f8add035a2b4a63fc1af035631fa71dc05500ae2a02441ce35047e090c4414e398a8e14fc3274a6d80d229b2252c841094a20a271ac241048e1f7a4c3c00d130d38c671786fc9c5b26d438b8b47081938ae2658dfb03ad0ab618782ad045519462b88650815b01340564e298012001c0624de38ace28b231cc63909bd28de51b81c31bc5389e5b48b97037628da710c34b065228b42b1856101f50aae130833d0555146628c80b71c4126f619889bc9c4b048c1478200932f068c58743418682265a089cd57083d00963cf8025001e044a378c2610de1388e0af82329b5b16446d642a7838e0c5c15349298bc224a2710c5f9083d18f618d863c8daf1b5c0f2476b80121daa503ca0712d1387e199830e9a1334240734e1d8ade195270dc56d0bd51bc618c86f112393866717892e9c27021c1f64e0d8022003c0634e09869a16b20abc44302ad1eb619987ac9c0b0d241708368883f0f9c212841e8de303f43784e038bba030a6fdc5bb183d37e619481149beb16342a54d21869e34826f3c56d1bcd08a60c782289be300b46f5c567030d37a60dd8c7e9bcf009c0c34de3836e2dca48ec31909da03f40a546fd867a2472236c03508d90aae08d851705561bf40ad4d4984a63522378c6f104f53766005800f00d51ec627983210f62157a6e9c207040623de016879891db00b40158290917722ec47b865f11d9033e5a68ae7019e2e4a188c31103c136ae6df8059009a0f7a6d2c007021d367e3008c8291ff0d0c47f4d9d805210326cdcd59004e0a42010c39d004136461c583e29b17073c04e86e89b0f159c2b1829681d3146c05a842d01d119fe2a485450cfd360e61286a90a4a35f62c9867e9acb0cb4280810b1ac9136611784d9045535661488d59030917b62b685ec9af71a3c7164d7389fa0dd42314d71816a10b43948a589adb15142f6412b825604940094b438646352252cc33d12d1099e346826691eb13f46b6481b903623d2523c78b004600340544999948e296406780d716850426282832d0211206e4cc881a9acf110426f4d659ab2200c1484d59852215c414a4219868202dc2fc8519084a0f9c10c492584c6249268fc1c71a3d35564d8830e8e03071c05985f90e01353e4ef81e49397272c37941df838e077a6a6c02f1ba1350629380b89a7f132426d84089a5b095c3144d2b8342085a694c4fd081114a629486d29a43149c09780b89a3f17dc3804509867e343c0ae85091aa134662c9867a9a2f277c0ef429f8df61bfc1538715053d344e0dc8c4e8f6313043d84d0386960da2680cac3155606e45654ced89ae13242324c3581ba2a4a073c425016e039a240c4390a2e12025d6cc3518062eb456e4c35986a06bc0dd8be6994f04ac0928dbc98730dcc3c5805105a103a619e80e89133092c11f88988f131a24195850711aa2ffc14682810f12048a534c32b04fa29a261acaad03462b02615c347049e0da2610c527025a02e25d7c32b0c96179407d4b8b8bbe18925b8c3210dd52ca60de81c1034e316a3b9c3210ee5022e064808a964314946124ab5849e16b2548c3a316052a0613182c694db08fc0c58ac08f631ec431e4a6983de0c3a52cca91165203745c44a559496245c0df892a9497244c4f981c31411291e5488a8101a62b62521c5b10f06171a51bca8d152606e454d41998b26015c0cc4a2d8b4a162c3544a27888a137a511c0510335287e1a98d1493331ad447b494986a628044cc45018a022522132c2650525286e0e4832f0bbe0944058828b04052866197831291e71ae44794a158bc201c2509c42d12d202d43944a0f88e60fe2075c42f01d5282e2ef8bfe940f38bc3754a0186aa08ac2c989ba93fb10b4073420985fa0822189c5dd0409041618986ea82030cdc4b44003820a000c08049f984a207241aa84011332164c2d649f589862ee20e6c68f039a0c3a4cbc51d132d26f605389bc8e531ca437f46d78dae1c4a4f8c3b1197927a60a282651a29272606089c88213042461a49e3854a02e2497c0b3067e24ba4efc7110de5276e2f0862293af18c42ad49d398fe068c622405b80b606623aac7550b8d273e08381090025272e24983f8927f13bc2e0893e939302fc009455b8ab6007a4e2c293052a00c40c249c384ca004a4dfc2570c591c060b2833f0e0126f62828122928319cc4a049998456266411749b187d20fac0e949af839e08ca4a2c4cb09ba))) (q (ReplayFast.packedGroup 6 0x28fc6fa8a57003e296c2b68eb11d020fd64ff81a913b9007e1fa8a35074628fc6fa8a570aa6166c00f8a2114ba1b343bd8d35127a25440f9817f837e27fa00fc3a3147e37d452b84b114be28d42cd801f13ba1d5c15c8a6114ba15e431885530b621b34722877a803f0e8c51f84b114be0fd451a801f02fe37d452b81af00ee248a00fcdf514ae15f42a9859b0d1e136c18684d1099236b43d98a61131a18c400f8d0d14b912c61d18a3f1bea295c2b88e810bd50fd61d18a3f1bea295c204859b0962254429d8a5b07ea1e1452f453b8d1e1a2473743f5946a154c1fa893d1a6a1dec349853b1d6a29842bc8e108a7718fc51a84c90d12135c52984630896237a258c3a3147e37d452b8a350b36011c0168b4714b60614138857114be12c4144898d0c220aa2258c3a3147e37d452b84090f510aa62a9801f0ab634d429d82a88747166c2048a3d12ba160452b857b0aa6171c52f84b114b618dc3aa8951168e1ea4144898d074634d43bd889d13fe18542cf489d9b8a25d420d8a5c8f5328840e181bf124604ec4ff4755881228f44ae858114ae171c52f84b114b6154c2cd893d1a6a1dec3668a5c8963166c023856d1d6227fc0e081bf0352248c51089dd004e12c43d98ebf14c2275c4c6463783aa28f44ae858114ae154c2cd8a5b14ba16c42ff863712a20fd43aa893c8c6f25742c08a57005a07cc4ff81c10352248c0a989dc8b8f154c2cd85710c6e27fc758807914b625441fa893d0e621e0c3c281d50b8e29722f5c9dd035e06b42f547858ae2061447880271442196e0e189228c6f07040df85eb9246364c510458192ba10242b385811d6227fc2f5828f131e33b43288a21037a069449189dd07b21ea22f5c5670d1e1a342f5858f0a9517ae4ae8a5f0812160452e8eb113fe16ec51e859b06160c04264868b09ae27741158211034a288431b898d08d61144450889d0d4a17aa2c0c56712ba28f4204859b0d1e1a3452d8a5d0b0216c42a5858b0b1e29844ee865b12a226840f989ff034e248c3b8841b12e9196e2ab868b07ea24f43968da90d961e1432d88e4928f251c0d4894292cf25e44b581a912cd257620484151d9a29bc0238eb112ba037c5084ecd882a28f42cd855707e23b2c498801906e234d43bd8ecd1d9e03845084ecf8ace01e406e895c9d9b29ac2bd873e9d97105420b877112fd386e34786891c35275e13889d69d8f06bc4ea4eb18d1e1a242b681f50be128f651a84151479263e34686890c9d17ae347868d0d12159c2a5858b0b4217ac08c413b83e604ea49ec01d1d61190e1f883f3131e011c49e45bd838227da1b6c5530c62167c3bd8d350f2e38cc1b686430b7a24b23d9c0310f6536ce0d389ea8b370e7470b8db31ad2166c76383ab074a28d2763c923073e246a2cdce17073a36cc6b4859b123e28cc1db8a3e8813136c264840b008e10226d9cdb3073a16ac7638ec9808e26840f986289d8f136c2648ec7136a102a763c4db099217842074db39b66385c2cd892b148a0eac52b4db38b36385c6d98923076228fa3cac9271ad1166e1ce87951c9a166a75fc30b05f206040c3856d040d1e5675f8df5073a1e5451c8d69124e3b166fa85731d873a0475ecebd13c9249e26d84c9021a3a7420747959d7e0e741e181af0f2a37dc4ea47958ae63a044ee45c78b6217fc2e3459b9bea24ac2cd8ebf123615cc740890f12621344264868f09b60c346d689371bea24ac491839d090e111c754857508da09c41df892708b624cc31886450f2a1b2c2d8892d035204344894ec1921e06a44894ebf9d7e0ed41de839d1c9a248a75fcdf51d7e24ac1ce8e4c9beb159c6fa4ebf876e295a75ec1a714111c8e00c87229d031a3c3468e808b7b16f47224ebb8c3a181c5084eb98d1a1a2c75bc5930cf13ad6346868b1d690e8e1d1801e9d6b164424586789c67154c1de8e328ca31a34344828b0ca137d6347868d1be9371601681f31b893ace0d689e6950b2a142434eb187ea0dc2757c45b0c9d3ab62468b389d5727740258a3e9d531a3c34685730a953a9e2bd857d13b13a960d48a7e80db01440364ea38bc218a268fc0bd1a3d3a861a586ae91ef0a2c47b4e9f87d2103a74ec1f3136936ee0f989a08f0b16246dd467587ea00743c286749d37112c5784e99833e2b1a74bc1bd036e301227ec4fd08c536960078da49c5f13dc0aa85329b0b0ca407d457f8afe36123b9c4fb0245056e3b98e2f02b53a5619483129d2716341c947a38ba21e8a713c0571b0128de51b8e26971709545c548f38d7623ca0abc26d02ad3a4618481d70b760bdc10346ef863a1bba03ec05d00f93a3e19689cf13860a62626c1b5033a31aa55bcab718993a3657c83b5162d3a2e149870305213a260df81bd03622ae2743cad90342312a738c5651ce134a622e8d28950b116c14a40d19332035406880d915093a1607080df14f53a0e006800701513a062ca854a9cff00bc1bf4383880a0e0a731c1bb034231aa564ce63162e06a45644e579cae11aa058c32f016139f60ce81b3158d39ee28380b09cf32eb44af8a091226292e0d789cc945328a45254e7791da3742280c32d0a0139d62c684bc9ce70ef466c49258286249234dc4e70d35313e2438a5583e61032514ca55037a07045144b299652313a738c02f070139be2b685f09cdb121c2064e6b8b2a) (q (ReplayFast.packedGroup 6 0x299a186c01f1d522924522810d0b1e0e8a0eec409003e01bc0c081dd1492043425841dd86da007c0ee8795124e0f1c186896283bb007c2b98e810b320774204c01f00de06042b9892d123e04342a6436d80de007c2b9836d0812247c2a6cdf50af510261b6806f003e102476289fb037a2872204c57d06db01bc0c0801f0ae604345248a2b1bea3a047598a6680df01bc0c0801f021a084620a8a6e80df102400f836d1d52163c03781c104210db60378409034e085620a89ea83bb07742364181803e15cc0c082150a9a0db42bd855b123d15ee489892b1d0218da2adc18108120db6765807706d901b600f806d079600d420c857a80db3934036454d803e06046fa848b0a770f5c03a42158302007c3ca821507ae37d4245c91f081310544984215803e249c4b1879509a2132410a8289896a14ca10ac01f124e0a2430b8214851316ec31141818b76007c754857300c6060414484090f2a3a7449385a112c60f8c1868e8101ba25544a181ad129510262048df50c4d102600f8ea9091618b21d1c9fb034e2762144c18100c616ec00f8ea907460a24762848b07c61022245c58f091614ec0d3841513f514ee20a89d8891736cc50842898302007c754892712c60c3424586010512163c51781ab13d5122e0c0801f124e1344264853304290e8e0c080630b7613442648599081214cc1d14409803e15cc26d84c909ae35a42438795081e28a447b87b3116d0e8e2cc818100c6007c236857307c63a041d18e9d03b90e8e26484db0c2616ec2078214861b007c2b980350992135c48c42a98f66119a0eec06306160c341808a29038239e20c0c01f03020f4c2dd81dd124e258c25a82890c460852144c6130c0229aa10ac6890d1623e4682884a83bb007c0c083c707a607740e08213948a084620a8a6a83bb007c0c083c70275060603185bb003e11b42b9830b09b60c3417c8301060e35a424387951a52116c14a81811bea3a040708e788303007c3ca80e1027727ec037c4151421007e2cd801f0276018c0ee8df5030201bc43085950eae017c740829d0ae208441108df707360f94237848b0426085406b896e842b1c8c3968d350f361dec10a8a770832260210ac215083229e42bc8e14842b1b344bf421394d610644bc421183ba37d409d801f04220384504421183ba01bc740854d0eae06046fa813b00c6007c2cd861304221c8c69a877b038228a415c8a170af2167a108c5bd027501be09d81dd1bea08440378ebc842308440ee8df50276007c20480d701ba25e46e28954842304ec763801f0302077409d84090b360fc43918d350ef606bc0e189d10ca21cfc2bc89ef1d6a084a0c0c3a314de08441d18a3b003e07746fa8a670c0e15dc09d853b13ce3a042b88a710e72298c02f87570b2a218410a83f312b200b42cd81f303020e6c138848d09161e3414482a88a770e8c0ee8df514ce06bc09d43a3842a07746fa801f0812011c2b68eb11d020e8c1f9894712a90e8e0ee856d1d0210247588df50bd628e210ac409042a28ec7588210842b07746fa813b08120854533856d1d623b0a10ac13b0032018c0ee8df5003e08541f285531b4634d43bd81dd003e10242cd82111d623ad408c8a6f0af2181c2cf421583ba37d409d840904223ac453381af1bee279a108c21103ba37d409d8a09141a06bc2b68e81139908460ee8df50276102434681c1034e299c4f28e1b0a7616545f641dd827610241d181dd148a08445248eb1096108461d18a3303ba291400f813b0b361c8c69a877b0d9a29320eec13b074628cc00c801f0b360774524855707e20dc43988783042a07541084215874628cc00f81dd14920fc409d80190b36155c1b8872d0ace1a3c3468b3b0a96163c10a89d9149e06ac1458a1c8277007c1d1813b1bea247c1b6ca4d0ee2171a0eec3a31bea28cc2b3801f0812166c347868d0d16011c70d894d149a0fcc2a5858b0b42077452842118422180452642118f22293209dc3a30422247c52280270276253403583a30b0229240288ea706d904ee09d855a86db007c1d18a330b360db22adc3a3148a27ec3c9855a8b8f10644b84581874628cc2a9801f0812166c0238e1b129a17f43678d350ef629342bb859e8423102410885810b8e24b42b68eb11d023b0231bc1a9121d04ee204813a85530aa432145c78b8e29bc204856d1d623a0450881a913d5171e20485c7147615b47588e810bd727dc0d489d48b8f166c2bb801f0c0e154c2cf877b1a6a1b3c02984090b8e011c2b68eb11d02251a2e3c78b12b11606108801f0812299c0238eb112aa037c504421180ee08421b0ca05037e2892109c9ed09921a2426b846306c22782108c931003e166c03b892b123615dc1088913042624041b6c6cf1a6a1dec39f4213803e10246e284191209084600f807712360fc449585770a9e18042dd84090b360c2c1808689060e135c11a82110cea189c44f890111c6084c115802d1452016446c88b9104a194407b893712660a241b68641115501de0138076842708d41858301045e218444f821312cd0d86225869311bd08562ba858b149a29442d886310d9501be0e08a4a80db009c2cd830b09a20c04036836100de27644b88233009e085405c80b510dd15f62cc8a28842308341088861121d15ee34a89708ab706a44ec44b1838227ea00fc3a30812) (ReplayFast.packedGroup 6 0xcec14f4909804630e2483c3311c4924161aa8d82920707d4627478982821e22480c00314d123de18f890881d7025c07547779d521dda477c00312bd1e162928d8f0f0a1e02476c5250f021aba147c335007a17a405389bd051e2432232c43d08c9239e0e4892891cb1a2470f48e386aa0c3a2cfc59f033a06cc561441f8666107a34dc23b016e1a6a46fc5111205234e18c86ea91730d3416848b78ef602cc39448ad958a068c58348ab9c322442229c43908a522860d1890e913f1bb4406489d8a06380a437c51f095e14ca2c0c42b0b01102628384089097167c56981a118891ea605a89fc8f4713e421485dd1771107e128841e858f0bc416344c78b96131c6a884c3099e34dc17a811c898f0bc417e8d37098e04723cbc9411b111bc616a86f08f2b108c5ba47938b1a235a068c99901a23a1454c80db165d1e464e4822e8157003400380aa8f1b13d41ba8d3b096a1354232436d86da1baa3c2c1d10f451e0e220812709311e06338866b0a951dee2888d988ef3148475047758a4a0542276c32f0229114e27680fd08a51dc61b982ea83f307e4194825e8eab01fc0158a748ea726d43d0840c8e9b01641ca473f881a234c00046678a22392c29742cb8c4237fa13cc45d1b8d09de014837c84eb199c165819484e7000c13989ad138e09dc4c1427384e609d413c898a8dc3163c511403f807e0ebc370473b800606d40e0890a8e73000c0d781bb13491c8e34686890ade3aba37cc19d0366243a367c003139a26a40d089128d9b14fc33c4463887612bc2314229869a0724131853913d2051c74888ed002638ec11446cb86060bd414846a182f2078a33acae515d60ea4573465b8b4e04ca328c00b1bb9154e29081508087154c0214643868a190a2adc34b0ab519161a38ab48c870b743bc46378c6e301460a81bd157518de31b8aed0366320231bce9703622b7a309c6a10c2606c40da819d18b5184e4e9819f1a2517fe1a586a8848b09145d6457d8362000205dc22501750c2e185857c8bdf0ea41e18af48bd7000473e8e868b8f06cc0ce81b5159516f600182008b3f2fa45fc81a7155d0fd619183f48b37358c35745818a1a14ba2bec003040515ee001830b05f2093c101455b86520da22aac72902b90ad612782b48aa3098c6ac454f867a046c240454d87622bda1c4c4730711135e020879c89931be4297428b85ba0a2a258c5dd17fd127619985df01f5114e48e875308a5125627f84678bbe307a20fc5df120d102619a812287eb0b7439d43a384c60b741a282c686db107c3a686ec86c30d8420d841517010d86636841717090c361278d2e819b033464742b5868e264a154c4f90a3e14ca14ac52509bd0a2e1918d02842b140c08a4213877a2a42108c2510ee9077605a88fe82ff1484214413b804626aa066cca108fa2f22021c6cf076a010a05dc2b1017501be29f85450bdd01b627c8df8803f00d400189531a15000e00f806d019a2884001844712c6249c4ff806f037e295a037c06d003e000c2238963124e27fc0668a211d52163c0d289dc800701b40378a53003e3aa42cd800314ae37d42c5858f0275000e036800314b904ee51f8eab115a2982001c06d019a28840bf806d02760a3c4c6801f08da09c44da81d50b363a74086895114b6153c2ff86cd0ef61e046b58791012a000a09dc06d019a288400f859b14ba077436681bf0276296a0eec06d003e3aa4236827114be15440668a210ef61e5c322863114c2164c0d689dc819b01bc0368a53003e11b42b989b50992135c14587b314be119c4c68963089e249c0668a570d4e27fc474860914b90336037806d14a6007c236828b14be15cc3d9898d089e132426b8467090e3aa434585a1019a29720c0c6110aa901be037806d0302295a037c06f003e11b417c830707a60ad4542418180da07740c08a5e83bb01bc0368a21003e37cc32d41818b3201bc00f846d0ae60be4183863f052a11744b18db1124e28a209dc10d13fd01be036801f08da0a2c52f813b1d5201bc2c98a610aa218c42b98a5d0aea09c42cd86050b3e1dec3cb8645088e258c6d88927124607044ff413b803e3aa4037858f027501be036801f136a01bc0c08a5707a635a475185aa830301b41fa806f830201bc09d4181803e0f4c3ca413b80da295a037c01f00da27743ca83d5035e248a036c01f00de383c0ee8181003e3aa4036813b0b26084a09dc13b003e0774036806f03023aa410a8795021a0f2c1088a48842b166426884d71d760db42ca84950c5623ba109c213042a0434186421593ce06b4515413b827601b40ee8181003e15cc537810d042904ee154846f074604ea10ac21514223a0410942a9803e0774036818114c604341b0406d80da01bc00f85730992135c6c982a8874701bc00f83cb0ded04ee237806f082a1064528897108f609fc4cf406d89a2007c2b9806f093a36c426b8ea90276164c24a89b503ba16644b189270d4e3aec01a83a311ce01b45088a65037e28bc6c987b314ee113c4c8406d80de105403643a3842a10545208a5108f60dcc4cf4215949a29e423b8a648277007c4b189270ae601bc24e813b003e07742b9806f093a06a410a89d886db084c186c9f3035a2732109c1a9037e27420eec06f003e07741eb80770425077603a806f8302007c037840903ba0c346fa8ec5021a))))) (q (q (q (ReplayFast.packedGroup 6 0x414192834906d219dc0c5815f033207c41fa8c1b058620c421886548333062c0af8677020a0c94502834906d2149c4fd852b00ea066413584350cab18a448085ea84d714ac0c5815f0a4e19dc0828325140a0d241b489fb1c0a18ac31485610caa39d42d441f1864a0d241b48e050c5618a471385610b4219541358bec831719dc0828325140a0d241b4852713f6306469080b9025a38140ca81f1031601d20f8c1050692149c05c812d1a4206541928a051c0a27ec0f8418b93121dd411f80b7171a2dec2fc818b10252626344849d17162ebc32482810b4226220f8c62b0c5203440f8826717da16843fe880f14da20a233bc1050cdf30644f546558cde19dc32a467b8cf6126a506c0b7016a21ca502c10506be354c12a89ea93ff206c35b887692c331344ff426b84d60b42185c30b064a25841b448ed869623b24ffcc4b0346325a359c8570d6621524fecd3701f613fc61e46bd90aa1af44274203849e0724192820293f7075c1b589578b76255a32ac2af0ca90a56345829491bb138c27088dc93d7215c35b884e91b70e2c2c5849a82ab130c0aa419990c2066425e48d1837e070c56c40d5972631f406a8ae690f327ac0b8467b887e19ea21ac431086a2342101c30d11b6080a43bc0b5016e21da385c8791cd206f438549f78d1a27b418549f3800227cc57381a118ad27ce0db8e9892cb000447cc8f90372067c63548f9997a068c62b48e9849e07241928ba7061923866e1861519e6182467c46158c06185467a48b7847e22da466c4e509c620ca465c51109921dea39dc73b125522be7528a888eeb200435987fe8e17069456346f195b22b1c0d48b0e840f08043d982070ada080232ac1cd0a9516ce3608854820b04142d984738a5605cc295804108e5176e1e283b915ed16ce50587a4820b04143d6833391961b0c36088f8820b14ac08289651279041608286c30d761b0447d88f90a4a26a42e985e50e15041629581050b6605d44658baf066624f22d9c105127a232c295817517fe176c2f28774820b14ac36186bb0d8223a447088fb11f21384082817511f22ebc47d83338a4a2ffc2e9870a820b011445e83330a4a23a445786550b66219c08280950de21bcc31f84930c7a03ea2d9c68b0282141c46a84df187a16cc0a848cb91961af4466493d919e1adc465486d816a02dc436493387b600a41f14915898a2452471c5910b160f8a210c5031cb9107628683e7084210722d9c5b31b29195619984c5087e045432a8d3691b700b46e048c5814a24ca454c1451acd21fe34581c911c521e65738c57034e31f22edc5d311b624f216ac87910fd04c616a880e825304c409480128b9f22a4466864111890d5e1ab85cf0bb623b24f7c26305a127b62f385d50a9527ae47380c887c337ac23683e093cf0f4c206454d9862084c2a68cd089a70d4c26945ad9bee16b2147c01108822d5a050c8e7051d026e04d80a08cab179432a49e18392094410048798c8221e2483c5071bf2093c0e48507120d272e27889ca93bb01040b748b9832222e24ecc0931425250e1ba84b507b9044e05a851b03ba17d40894799812a18ee6848104883f00f420f83330bba250c01682110f3109a61348e0a8143028400942bf857e18ec6be40ab815636fa4ebc425016a1ca24eac0751a0123fe4e083808cd319a409a48f784a63a8a31ec5bb07f113ae27586410c791e4611d81c711ed08461a985e103920944108830b014a27a43c847298e5223fa4e9c5e1014e27d24e8c3db0b222612473c25111cd273613489c8853f0c7c0e3829e938f141c23347958a3617dc05e81651aae1e524e1c3e702ca02f42fc8b6c9383002c22249ad85ca0b324d5c1c906aa094420085ad09b218ec2c98bed128526a629284ff1baa34da4d2c5a30c5926662e887968b6716cc69b49938a4e333405c47758f021dd241bc335133220dc4c98408813b02744cfc0a3002526660198703176a24f24c9c38312791c2e3c08150820f110409381070e15264612783f4931f05040b7498d805e1c624c5c393072a14fc003837e930723545ff85690b961e042a9498189f214ca4a3c9470a6521c61918db8903702dc05a887088e7206c23986c10d7623f2239c81b08e62332401c1ed11dd134e4e480b888e71acc46743f784c6200c14c433b83920bcc134820309a6250a10bc33b031608fc10b415d8ba2152a072c3e702ba1bec37f847308ea1b541fb80e5074a107216ac80505aa207a4bfc5e1061925e60e3823b043112a611d81c7127e12a447b49758ac216a24b8c47b08ee2f3a4b7c1c9046525ae17d8d268c632f3c5ed847717a51226318848892cf15a42d9854a8dcf1b9c0d381b316c9258e0d281b11555257e28f839a846308c44af8c7103422c624afc1bb03462b324aec62117fd2566197865492ab305c57781a118b9254e22a84b8851313d4144495186561d9a4a6cded02a1252e0bd89c289df15cc3d942ef89de0f9c17749478a4605ba4a1c2511a4924de27f8936927b0cd473d49378ac6158406141398016001c09c493581de0a8c090493380e211b4206469b88561a6a498c143143d084e1da8212847b08f468f486f89ea21ba3c1c5270f0524b61928c2a88c713d423149298ac6373a185c2f90615249e2ea8934923f000c4d2490b8006242a48cc0031381243e00189a8853f) (q (ReplayFast.packedGroup 6 0x157c3768d0f05b509063f78241113d108e6cb88eb0fe220043e685bb063a0d6e0e3831584761b9a16dcd990ff9090642c87ff01661422080cd970f9903ae42480ab01d60404120881e848f1f544194241984e2dbc19c41019062207c42480ab01d6091c3fe8b6f05b61ff442a831504820cdc42b85210202343c3938d5106b60d4416cc2d9101d0b6e16d82410f321f2216dc1690fb1091e5b782da84332504442415b8236056a075c849043220c461382470fca208c0758821127e1d0c3a58d0f098207745b88d4a81d7091c3f2824309f2091c61388230d0e1f9421187c1027a203437984c108ea03ac40a8947096612d442088190a2a10e42744423848e1f9404b8c27104605a44eb87d286830d043f843f990b21f344068b5b127d091e1238c270673215c16dc6b510a9091e3f684f90c760ce421186db0f92217412386f30dde124c1fc85bb1a6e0cbc16d43f989e20fe2211c1690fb2108c31dcc2710ad18363248c768847025c12389d686831ad43f742399ca636343164219909202ac41887fd0fae0864306882284331f5c10c84a90f8d086610c863b0fae25e442b421982d21f5c10c87f108461f3a10cc7d7038e08e41a082190fb90d0604b8239038e1fac5ff85bb17e61c3468783410ce11fae10c88588faf20c43fe87d709521fb23ebc81f0ffa01043eb463b8db61ee4120863a8faf1fb40b787d90fae260c42a47d7908224bc37d870f10aa2ffc2dd809717e51f5635a88348f8f1ad43f8420396e20254379849307f216ec101822e8d870c94361479583920d1c12a832508ce177c24e84cb0616374a357cb71012a08fc684442386821bfc36a85188133026468b880c815702ac424428192821aba089c263053102ae0898851084602ac0b68281105e1f1c3fd8d9710a613c447585bb02d61f5c1a08095141e1bea2dfc3410fa90a064188423015605ac3ca40ab80da0d1c12781c9125a15ec472816b02da0a0411780ab1c5223a2211c4230fd620bc47585bb012e05b43e389cb108d108e418816d0fda21743e485bf0de613c404c83e708462cf2428c84f10a220c2492ccdb19de0eec58748f385ca205c17148c78e9a22d22fbc5f70bea200245acdf70459214642886b891470f942c683dc91270b6c40f46b9903e1ae442b48518082309c3cac7fd0f2a1f62089c84902261afa3eac16b0fa9044e42781130d62365c42b41139b2e2164428883302d6044c3ed488f82d61f6a35fc855103e1afc427481d903a208c42986bf10b1207640e86b10d72208240ec81d0d6a21422ebcbff0bae131c3cb488d8856232a43fc4c7020a21f629f87968cab19b44a08c770ca921e60e780128247273c09141df846e077a431c67f08011cee19589248d8f0b7436346c3935621fa331c8d50c962ffc0a083230ece16d43cb45bd98ae06bc65e41cd86560d441318143039a05f44a089ba8a1f1a2c6818401112a3732224c1cf102d0af619581c90b7a24c20c4c6890a7206242658a1a84df231c45a40e7906210c443180e704de010439d428f8d86213a137c0e710c6149c36989ea82a313fc6fd888e81cf039c590885702a21aec40f415183e2039c590886302ce0a3c13788570d0e143c271885d0db61f2441d83e70dda1bcc36f813d057a124c3b7866308920542147cb210d6509be3448527028613fc1378c1f0b960a3a431c7d901ce2c84431885690e305e4000486383e21fb404b824313ad21763f6880d0f91211e3f5880d0f8d1ade44986b71121205e1a68db88f031e7c6cd47758a0e2ffc03781048e7714ac49e88f30d8623ea156c1c913c23a4400182ac8e0322a400940e781ce1ff20c5c4e309ce218a073c0e71832062c41a818b01ce1c0446f8d310d361c060f887f08dcf203404c8d4e831707c40c580e7111a1b9c43e81670d36218a373c23b0e0110ee4e187ce8317062c4bc87ec84df0ca434485270692050c21d864d09fe34dc08a84df0b960fb404380891a4209ba36dc097012a21722dbc5b707d91b062d0862a8ce320040b287dc8b6f16dc18742078662081a177c68505dd16be37385ae8c2b186430a466b868a21c2199c333108d16ce0f888408a4b0f2c22f4229849e2d0a0c4c32b04510546273852e820b0cbc621811481cf1ff40c4881f0b661b0c35d81510fba1aec3618853106a059437d86ff0dbe11d40828a0b01cd041635d81050f9a20343f843898d76215a0a8c7d90a4a213c263816502a21bec338866b0f021b7c63b89a917fe195441d87c9123a20120c4c1890d821aec1c4804110b10e260c480410d7620040c486bb008220d40c486bb00821e940828bff0b761fc4073809707121b6a073c0e70fe119de3ef880d0f75039e04b823b01cd1956197864b01f506260c481490fee205c0ac80411a6607c4306c9790fc906263e087f703e21a6c3f24031831200c401684088af7075c4ab8e90886b1494022894c8677258400041f1820a14ac0c5867703e2213443c85e10af625fc04f8347049e0724192814304220304187833b1c0907c6082818b0cee2c840f88105031619dc5908167109a080c2ef86b2840f26f4053820684d71cec489418b84d6062c3d68ea30d7909ae082818b0f5a095435e419986f20f7a0c5c105183228140c5819903e314ac0b889c70d650666064842b13fe2e945c4860d047e228a0c5ca0513f6) (ReplayFast.packedGroup 6 0x5cc0ad881e82e7210429584b71c821f6433e813701ca0f9c407415b84a60fd20a5c0e904e202ac0a58a190d6611cc0b98b210da609140c58401099a162c6b182ce829703a408382710156286435987d9164230942008511099a130c32c8473048a265410b818b0b161c846b1837508d603e4085814b1082203c3e4833d02b5052e40888431c62052a122c2530515085e41d88410a9e203a0a5c7ef02961f2a0c5c2530c5505ce3598b211c8104161a6818f13dd03a635e80e9020e09c4055852b020a0a3c1318172820b03a44f580e70c9a39040838271015604144318774820b062c3ec85111a0a14bc3b6876f1a1e1b7c08286fd101d081619b833d101105ce1a3832f02e21a7c10b410581ce20b427487c481d31af4083852b02e60cbc1028105020e14ac1b3817102121b6413880ab068e140c19781150c9208142e88241046a041c3ec89eb0f2e24145168d0100c6213c074880e820b1af41978503022a1924082852b0482041c13880ab02e605c41fa810900ea16ac0c289eb0fda213c4828244820b1384295810702e205cc082827101560424282c1530d2a08b2082c32304e202ac1a383690a0a14ac35e820511aa1744337828d020a12dc20484051145090629f8541048114564f385aa8a130eac67444f1898a2ec2264c77d1b39041e02081070c9a1aca083c271015613240208389103e094c1fa810700820394237867d1c8214ac25b842b19e10396072885689cf1b0467d862889cb21e4117414b863a139c0a544c98992059c14744c989921e92270c64d0d79041e420810709c2039c74a80410d65138608384c98a5227aa251c67b092d041e13880ab0a562104073817506a6041c08489c91b16264a055c4f10ffa02ac25184e10fb227ac359864d1d2a10ac2378e410a161dec46e84c889c314ac0b884e10a021f64046842b116d138628a846f1c82142408087d909c2139444644e1907a10ac27088ca8a2f046c40745158a5605c435e864d0cc6142621587d908de390429584b7026e142408d88cb09c2202a284c0c9017a2d8a283c46f0fb2215442b832f06260404326883111ba203c720811b0862199a147c28f103d13c642084a30cde30640738e950d6512a603f8012894b3adc54044a381561e721f3c11b17c909d613a83a286db07bc0f6840c81571ff4402804101550b3e2508d73094902ae05582cf02ce1f22167c4a9103d04f626d8d54815712a427886b30c9a039c28684e713d602ac2fc80b71062210441d83e70a320db421c86d5059d02ae34d80e709ce04f42958835108a208c41f87f107ce128c12a8581096e1db411f8a03015513c634d86b3065e1eb418986b68947128c41f44e9901a1fa2263c1cb0dd113060118dd089531aec02088568927187c1154475915e069c0e08b3e887724a46e785690c49109638b8b3b0c49108e00087170e7d10860d78b64875b0eb455f8c3f035e2fda1fccae715d60ed4571431986fe0c62179c2f30e550eb61d681a303762b421d6cc7303422c721bfc37f0bb624921bfc3b3077e0f0457d435b95da32fc1d58cb686b32c3c72a83ad16050c667468b0c806700cc1bf431580ba04d2185caaf07563032173c0f11b6d0b6e3528c0a858f0bcc16342ad9ac218aa133c00f000e3962058c0b10bc61e12058c5030162192c3c242418bc6108210bcd7b0ee900c619a8507181e00c2101c2fb060608ba0f2c4c7080230942618d948203131c43f86ab0ce61952075c7b702361efa072c65f101d038e2e2845b018502ae2898c28812b02ac42480eb01c620c40b5810102da09542bd81c9068e2dbc04a87b70fb613c4101409596de0c9412a816b184e0d1c0b6892d03ca0d0c3e48217012a13c45b7832504aa05ac613834702da24b40f283430a3a072421280b5140e039418c882b100e1b041338bed061507960e488590f9a0c84503833d09b20ab44094101906209540b58b6f02da04043ec834303ca1f2410bc321140d04060b58101042e350c35787d0842f2dbc447410184aa2dbc0f2810102b22dc43768d0f1b2e19c20f2c51b0f961ffc6cc80b30df61bfc36f87150dd6234c173880707ea085c40840e390621fb4075884901c6079411dc16b0fb107960b683430f920c7450340e381d62124071816d0db6309c3e6831d0dd61bcc24983f902da309c3e684f10c7a23aa071c0e30fce1fe40e3823b02da1f0c6cb883503ca1bec2df41e5863a024c36f870f1222079441985bb11d5038e120816d01c60b6c0b587ce85b7038c1ac835b05b623ac2dd8359038e198418e831486b719843fe831d038e08ec37385c1111d0b6e0b587d081c7056428e82db0a3a108c1ad88eb0b76038c33b86ed1a1e13a2071c3430a3a1b6c071435b8a3a056416d83430a3a0d6c211c7fd1b321bec36f870f101a1e443e5435b8db61a2447585bb01c619dc3dd86f3063a38ac12187110dce1a840e2866b0fe5038e0e380b30476366437d86ff0e1e11d438a81e31a56038a16dc7df084a10ea120c2db098205b4211835b0db60d2c25482410abe1bb4687816509d329643fa44a98f721eec25487ca85b70b6c260435b8fe220043e68859063a17041ad44c186b205ac0b686610f9e1f44211831d0476071c3ed85c10dcd0b6e1a2816d0db6108c08082410abe1bcc38882db0fe21e4440042db808a210428b816d0db6))) (q (ReplayFast.packedGroup 6 0x1ae035807500a60f6a14fc685053d09d6131834504e9124e19186c688e324743d784ea88cf201441d864110a90c3e47e8045117d0226044830e838f092c0e3435586aa124a229c2511a8d0d661ac846708a611c458244bb91f61d4445e434b82320d2c3018601193912de6ad8396895b150c36644ab8e0a300a253c2611345127648f890f034e242a224c689089112666568cb1074a2b9a040c081002505762f1815c8843108454d8b8303422dca210c421151e068c54644218376108224ac49518ce06846114495837606bc5f544738f5a2072238c46707522c5a235c0011cc6265c563446786b2114c1df83a7160d114e1e183c10a110b264a082c888931a2c40e435986b239541e283af19c510de66581a318b90cae4f789ac82270cac08944318532098c171442b8b7a2b9a212c2e312a20b92211c3ab13e110464b88cba88030f4c2d5428186a20a02104c2f10411084e200854d042617ba200c54d08020edc1cf8b0688032bec1d58cd487cf375c2a9437f8a7e399a1b5c4f909d909be13782cf11910d2e654861919f90bb617686d68613098426f43058a7e35b217bc2f7061205141a383050af63a440528824860b051c0a180c505ee0504741836a85ef093c129878f0442093c1a583e709ba0bdc265830503ae16ec1bf80070f0217ec4da841101290dfe34a837e87cf0bdc0a083051ced0d2e1298221049e0d2a1ebc0930e510d2e0a381431a221e3c1a5438980ae0312099c1330cb60e1e18482f703ae16ec4a7437f8bf61d940ff434b8bf62cec0ff433f8aca15ac31643378c2a2384307861d19fd0cce5f881a7157100fe1eb8dae806300c401f43298062226210dc03104350c9e01886c4863300c425543178062129a16ac03109590af60188838855f0abc15e82d503462f5423c8cb485df0ccc613881c85af26141c683da80bb017402783de85ab315423c8bbe857b331c0d18c58855f30443a08c0c85570aac0da81bb12250aae49581b314110a3e05f812a8517125c29b849884f7187c11742618d1a1a3c2a5424598a22b7c0d58c80812b00c404a42378ace16920f8c319051e07c449283b719bd07c61e18e7283cb2b4c63e80dd1681074606b8b86838f00c4121888682e32b4c63c83b718f9059e06a80d901c22a4a04dc3311b7a026c100416585aa220207cc0f9116105461c38cba826b035c55740f98d6a22ca073c031117502f601888488167072419582bd12960802055c3530256064437289cd05a1028605380a10bd20c3204cc0b710e900c60558031100901be67d840e806300c403789ea806300c403783888063026405987950fda02cc74a8831017a09c404c8795006210c443840bd81663a5441884e30862039c28680990f2a1f2446986df0ede14bc3f681511c81026603783890ffa02cc04c8495138e12742d9863f046d026605e809902ce20c43ec88df0fd9026605e8099106102f674a80b380de1aca04bc04f026901be020879d0a5202cc037834b0b921f6404b824f0392136448340978166032403781f1017a04dc04b87ad1a0a16cc05a851716c102f6059806f0b922ffc2e985e50f2d01be3ec806f016602f42e48c191082203c3f68249062e235431f82610dfa35c437d808d0e36102407c82d704f502f604b884e80df02f4059809704e205c421b85c902ca23545ff8569006201141a5889506521a2c4dc806f000217fc32389a3055e079471088f882e31da404b889110ce02cc1388031085621c20b2c8d517fe15a44cc40bd8166225419480970d161b4c2ff84c30ce6307c6ca85b51b9a09642ad40b38d7a025e02087d904e2135c05980bd02ca3a542e48bff183221042dd880f0dfa1fb441886fb09c6025c507416583e20f9a05ec0b30a56175c0b840b38b92135c1388141064e02cc2008b2104a61b0c6a480bd05161a7419b866d05720aec21288d71c521a540e8854b108209c429587ed048605e45d68bb717fa16642d1847909760dfa05ecd4905a6210432c87d90556203a059c165038e0114420850d0fb21ff405e80b3067e09c43f6824302f210ac2aa808d0845071e0b2850d0fb21ff46cc81c70df5059626b80c904aa28343fe842b047e2e2205ec42b048a20c44658855027e059437f85b90daa02f2153c2570c5502f628580bd05dd08de2378e410f92114c41d40998f921fb404c87fc838f04fc40787fd04c20cf442a87ed0d0a0a9a04cc179046e071c04c441d8dfa05943fa43898712207a167c2cf119d0bbe177847108390f9e1a5832908ce177c24e84c313fa166a1bfcab71bd6327a002c34d0009026618e809881c713fc071433784a6143a167c46f04dd079675c81e4857f17644d2428f89420dfa145c54510f909164668094842f027c26341e586060afa0a5c0570295062e0da81b3161d06263ab8bac82e708bc0c8861e823b187c08e415b805e27d209ec4dd0279052e3ab819b0b1e0f8a083ce650b5104060a3844881d3234464b81bd161d02ae0748271015604044c8828f04a20624239410184e202ac07481070f3a14ac1a3822902e21e2435989f90d7903a613880ab01d2056c200814b01ce04042398253048a19fc4ca85f10c51040613880ab01d2056c20086a30296041c348832f020207942c587d902e6062c102850682e7039c420415b81d2052c073810704e202ac35983890c9a) (q (ReplayFast.packedGroup 6 0x53609b86511b92154209ac9b50e8a011c69d403f86ce00fc12a81790fd900fe0a6809504aa02f41388e2d02d63a54129803f10de194c23380c9016a2dda01fc095017a09541388e2d0002053412981e503be005409a8365007e3a0c05a8a8d146e06ac6c08b6483bf02f40b581de829b0c8418d8255017a05ac129816d06be21cc435814d10b504d60008015026a2da21b2c0d301ba2a321afc1790f9d0c8604a8e9510a907960b680bc83bf094c064414d8126077c4ef8910807f05ac12980c902d609541298a0d06ce2cac01f814d136a0dd45928075036e29ea0a6cb2f1a76103459684cf0c420a241da8b30807f094c0b58a0d06ce2cac1af8365127224ec74a8255007e34ec206813d136217643108de11666119c335842303c900fe50689b5164a06dc53d803f03722cc2072c1370f920254407833d023603942908779184e05fc05a80c90cb212845b083e509020a2441d40e5812a3a5442a84f30642203c37e86fb0dbe053408d867d01ca2f8c61980df0fda09545e542a989660aa2211c861032e25ec109441f847e225a1cecc631916067460e4319873a0c621b7c39d06dd0dc61ce8370862f0e7418b42d5873a0b521ddc3bb1051101e2ce8828877b0ef441443b9877220a2034c06910510fe6217882887cb109c41443b7876e20a21dac3b510510f061e0882887630ec441443af875e20a21d5c3ab10510ea61d48828874f0e9c41443a5874a20a21d0c3a110510e7e1cf8828878b0f1441443c3878620a21dfc3bf10510f8e36e84aa84eb0b7413a42c986a20b2211bc58f046d00fe2b2803e86d70dac05e43b38dee3a4c0f840338aca00ca04cc0b501310d6e1d98828818734dc4ac80c2819b033423c847717950c4e5e280cd08f6324a0a2c14509ee137c2918d78861716dc26f41e596562c9c0d68b3083a302740b741678b2a017c4af40d582ce03540e88ad281b7079406d8e5e819f033c2768c35165508461258210861310dc60b4211849a08fc44d416982d20842156c5950b1e084a14dc499105107c60f883e5105105a614d816918f90a6e30e86091981084665e860b199505c657081a118a505a63038c8282a310545a6413986a6356c25b88c705363082073c10719090276281809d024e054420283ff080e17842ec85cd01ce20a40a1821104c218e405e8d8f06a605a47418139073602e4260899d042618840cd82e305b205c2108c3530b4202f40b48e8302721b0405c80790f1608841718d0082a3054404e8353017a148c137821101721e4c311421186a604e434b8452813b039c4148151071a1e2c108809d017a0e2c293814309ee12cc3c1813b07ca134c1bb83fd09220c2204ec21101ce20a40a8838d079a1e0c04e81270a4e10a40ba421182a22c84293858502af10a405e41518082055c1298151042109be0b480bc842319f416c82e31082039465d8cc5082a333a0abc15102ae039c4148353017a309c291816b02d20b8c16c8e83148e04e405c8dd1133a06642d0819b02e3212c33e8423049609ba0abc2510392252433e80bd04a207240b880a5083e084407388290a46134c14484e70ca6055a0b8c3530d2e08ba0a8c17101ce20a40a882ad06f2058c1ee42ad905216841a982ad0d2e04b4666819b135d0ab6414852709a611040b1849682e3039c414815106b2058e25980bc82a3149c1a9802306e61df405c4139930e04e405440e782e2039c05e816b05b1039e70b80e6820f2d5406f8cc481cf0544083816301ce05a4156830b07c50ab6060839d05590c2e060839d0626038406d8a2106160ab424c431381820e7448b8ae701be2a0c18584991ac20fe2185c0bf01820e741a98143005e100c6a680130b5a110421e84430626159447f40e78082039a06dc0e101b62d32073c151073a041c18583e306b619f40738423998a0384579435b820e03040a8816306b60e74185831302be15942d4858b09790c2e060830a86b70e7424c830b9ac237dc5944151873a041c0a880c11ac2094c17182d900ea0884128830b00d20fe2185c9b513a905460a8852704a60b8c16c839d00ea041c05e8499062621bc0af86210aca0e04390802f09e2127a0a8c25104a60e7403a810701820e5416c82e3008219f442082210bfa0fbc1068499062626d431089f312aa0d6c18585b10ab202f429184290972116c21186930b861dfc3c3857f02a1108e62f81a115e10c4e33a842309d632c2083c12705b2041c1ce84ff118e0e7403a82e3062513fe27f85038a4602f227fc1071082094416c82e3017a041c1a980b90272261c1ce8075184e05a433e80e509fe02a42768cc4820f041c129850305b30b6440f4503873a041c03a825305c6109c0348ae689ff01a454944ed81ae034c5414499893230bc57183ab1955139606c80df16550c4e0b383e2820f041c0b8c2e3024f05ac05e410786a6350411781c905ea0c0c1ce8075024e04b427288b5017a05ac083813102e1041e18984ed0426041c437837e89db26d474543e398fa2b4c1d58c7a82e303440b3802f02e10d661f1835910510f7e19f838084270f7c109882882470cb409144eb87860eac65a44e987de02520adc37b0702056c21444c5898a1c22271c19104ad13862ee809489af02e40b744cb97fe36143b08174898f121c745433791c20cdc30d86171945130e29984f70129) (ReplayFast.packedGroup 6 0x8d416c80da80730254027804905b2038404a814d15d2015401c8ae303e2228c0298149032a00ec6bf8e9a80ab092c11f87f680730ff40a6837701c200e457489170292052c03f823500a6004c0a2844301ea110454f884108f62bcc47183550d05014e0708ae90292053402a805901822a7c1ac8ae502de11e40538841015e147c46d84a2809302540a4814d046a0b6402983d3070618b40398211014e0124060816e80a702540a480e1029a2b8c02784b31082014c02a8059027a2a7c5728a9d08fa2bcc33e80af0f5a39246138af108a2023a029c039029201fc00980491c19013e4b681c6809305240ca80730f5a0bba01cc0a50146220c0e88072803b037c0a6801d079e06245a5815116a1007604a80d9029a06a43be80230f162e540a9803900a6013c09e8b7d17222d7c5ac858908f203bc02488410e7a126c6ed875f023e007418b8159171e113c0b78377173634f405384b100e506a606f84e5169e1a54026879f00522cd45a4844d049620620c4c3d901b21df40118b9702a606a45be414d829a02520bac33f1cfd053616c8075046a053419481c7039206ac0ba414d85b201d411a84f7031201cc10881c90b561124171814d0356036c052816f0286148c09c89c906b2084c1fe84031152254a0e1c0a702dd06ae10380a701b5065603f80c5813a03120c4c1890327092c12187e4831308d4751414f86a6148c4f14149846a05220a6c23501a2084403981c9029a05bc0538094829b08d41a9822e82930b8c16c80d482432a1c1df8a888207092c43640ff96120e7c58940ed8c1a0daa057cc271105023e125841e80e7092c1268243111100ee125824d118500c643784c50a3e0ba47294017802a2ab400b8bf90326005c5fc8015155a023c5db803b026a30040398c0b0e5e00c41518bfd015e0c643ac80010a6a06ac49a812117ce2ea407680dd01ae017c59b8b67005612a2057c135180200540578aac80e700545568135180202bc00a8aad002e2fe40d58be70b1604d4600890f134e06541e4875710c22fec160801900e630242b186330c3e070c5394017826a00545568c01002e0f1460180af87762fec0a68e3f17f9005e0478bb7029e2ea40778015155a005c0a68bfd026a30040c4858d07922fec0008073089a302416a821b0eb61d741f783f107e635ac3da8c05166e040c07f8271029210cc0578d7f0f62177c603843b05b60c9a0c4c015029a2ff40478bb7026a0624129872e83130054556814f175205345fe808f176e04d460083190eb214d40c4820e829f00540a68bfd043e00041298267088e0054556821f029a2ff413a8c09051a053a13ac015155a04d46008c03078a023c5db872f06321d643cd8c0b0af212240c4c29d0311099e00a8aad026a300410f8c03078a05345fe82d50eb634d47198bfb012a0dd415e84f7002a04d429981671759087e09a8c01002a2ab410f83c10001087e0a68bfd002a2ab409a8c0107922fec000801900e6302410f81c3888e070a10fc28d002a2ab40a7c0dd0e8e2cda047c015155a000404780dd166d023e09a8c01002a2ab40478bfb077600640a781c385aa1d6c69a84e906dd053e09a821f1801023e04a81c31806005455681351802023c1d787ab17f9023e0e18c030aca0054556813518020f241ba8bfd011e2f9c0d58bf9029e302c15d87a705c60b8450c8d3d181202f441d816d089e0b9c5d4414f802a2ab409a80311801023e0e18c0307922ff400a8aad026a3004047814e838700545568135180216645d681c3011e2fe460588d900622ff200ac075002a0f2c0ca421f888e11346d08ba8803b113418b4015802a01d409a8c01003a2cdc0ef8bfd04ea087c133873c843f000409a8c0100922edc20b821f16cd09d600e8b3703be2ff4011858902a62f9a0efc0530f1500765fd8015000201d409a8c01003a0fcc13a8b67009a077c226879f1751077e0ef831684eb000404686e284cf1d7c18c421b85aa077e38e836e802b11bc00a800100ea04d460081df17fa0f441e58c0317f6301c1f1821b0aee010c5d48b370eaa2edc4e8872e83bf11bc00a813503be300212ac51f11e9094e6168bac83bf11e413f8bb680e7112c039871d05a9053e0188c0a826b05345fe81df026a2eb40a780bd0966160a10cc16b0191077e0a783cf032b2ff40a6c14d0001064e0e18c02829f053c09a8bad026a300c0a78aad076237dc5fe414f826a300c00083b507522fec22f8bfc826b000409a8bfd029b1054603413d829e369209ac3cd00ce2ab400083b71c7e2fea08dc2b30cc903ae31880eb196611f466440eb88f2104201fc1df012a02f427b803f0a3e14cc2598069017a00fc04a84f70a3e14cc259807502d6094c06483e5153100fe04a8e95108207940bc803f017a05ac12a825301d60d1408d826306460b7409e8193029a04d411d826709260a4c2308d3a8327079412a825304ea3a0c12982750746064c32182dd06460d1405e809504aa098c27b813d081e098c2e685d904321ab44e2411b900e1fcc3de88ab0fc103ae0bc80951d2a079405e816b04aa094c0648137108203ac1b38b6116be046c04680dd15161d4c00a897b033e2d7208dcb23148e3a0c0ca831a81d7046c07588110fea22ac3f1431b95162d741b381ab16bd08ee3288e830cd1077e05e816b04a628320bcc23b0179)))) (q (q (ReplayFast.packedGroup 6 0x3e42428141070e25140b7803f015d03e6183830105f20a64170827301f205b41b4803f136d05b617082d90b9e28c2096c12d024e066c17183ba821701f425c41079abe3ab410940e381c624ac1da891a81c70f0c1db8a3880fb01f4161808c80fb01f41718267177601f4172864d007101f603e80e3058201d4161810707320ab46f285a901de24dc2b0816d0745041e160807d01c601d416181a90536224c16c82630216041c0b7410b858216ac280810b065a3b241484107869e35d4020810683530b0403e82c31d2501f607182c100ea0b0c10982770c9a06a40a482d904c601f41788351069e05bc280810b1aca0a4402381f30c5a207203ec263073201f454041a9858201d4071827704260b8c0fc834f035107e6160807501c6084c6eb82c100ea038c13b816f065a042c280814103f20b8c131864d0586084c1cc826700d2087c1c98b39072a151445c800d057a26f41f68457029a011c311881c857b095c1be41f9858201d407183270425038e161808d01c5045601f862a82270eac1d88be081c7116c1608075057a0254089864d01c6132c44e811505ca224c0fc80da8227025422e83d1137a05040898455058600e434582bb05d20e8461289be87a3277401c41a985860b041cc8dd7167227ba0c4cae715ca0ea457541138586117422d82c100ea16ac2b285a90e4215142c7831b07a235a4392802f0226062444981a90996188406d41a983520fe44f9411385ca0b8c0a6864d1ca231fc08982f30be219443148e2304ad0f4616085ab0aca1c8418d845b113a00e21dec73b02dd0eee03a83e513e5076e0ed8890875f2eec40e4151875e05420dec1bd03622ac21d7c3af073e0edc56b43af95aa0eac64343a786ee10321d1c06907ca2c421d0c08d0d7d03c60788b0b0786339a1c1c3bf07822c7a1bec62b10390dee17289ef05c5052e172814b05c50dbe4fa829286cb0af413a89b284ef224c172814884a709dc129898a84ef36341bd827706fa14fc2ae835886bf09d40cac40b099e0a4a0b5c16b032a05ac1af8af9073e2c120adc0750b160c6c310803f0a7e0d9413f82bd04ea056c0d483f902d50d962c5831b0526140c01f816f12ba00e21afc16b07560edc669411d823a152a1adc2cf0525051e13a81471a450d5e167862104a6055c11c435588d6108406980d7151229f40d18a7e817b38e46f2407f80fe02f219fcd39017906260c480bc806300c405e414f829e02f2154c2a90179095612a80bc8433086405e416782ce02f20a2c14501790ce63a280bc86531c7c05e415b82b602f2193c3e701790c864c080bc8637154c05e4289851202f218ccc27017905fe0bf80bc862f1e3405e43138f4602f2185c46301790bde71780bc80db01b405e42eb8ee602f2173c8eb01790b765b780bc85b7365c05e42d59a7602f2167c51f01790b0e25780bc858312d405e42bd89ea02f215dc52101790a4e29980bc851b13ec05e427f89f202f213ac4f7017909c644982e502d1099e29880bc84a721bc05e40fd90761f2407e880482372b5c560804b0b120632078c3a907622c52040c0f1023600ac040424b84a202ba123c40d0129086e42081370cfa03aa050c21b0142025211fc2af0372067c5e0421f92162284495421b83ca025447382ee841f250c05e4207841e005c103884a841f167c0de8962840f067c0db8ac083cf184c6f38b2883bb311c0d08ad483a301646ae407f810e01fc69d41c7878a0efc56c41ab95ba325c1e08c9e8353091c460419587820e9c1ad8af4817f02fc4d7418989ea12d422e845508b6395a044c08906150336066831282a30544644416d8d2621520b5c16b19b22bdc1d78cd082d705ac1dd83a519c105ae58183a11619054656c83a51919053621882e4829739444f74149829605241db83b515d5052e6568ae7077a32f20a4cae3078632ba08fcbbd155206845e040ef81de339458983a519b9041e25687208113022426f40ff987a3792077c0ef19ae0eac57f40ef876e03fa072ccc515e60eac65d40c595de33041d58cb8811b02f46cb80bd02d61f6404a80c5017a210442b803f02d605b419087c901ca0fd40ee86fb0dbe24442af87ed011a17843538071118a37aa035c02300d5031605e816b109e05b4062842d1b2e03bc42b4103893a1be436740ef8fb21f243f680b504920f5a062c0af1b2e05ba057c0950f5a26da051c24f068e0724192884d09b20bdc7148d25040223bc5bc408f819228342d74053941a1cda027ca19007101261e783cd1a0100ee20a8417173100e619c881e804f092c40f401d817a0074013803900761e2c024403b85c6009c02680391082007416c803a8073147c0a684b30985009e0a68149004e0b8c00e803910820b640274027846a12cc0a582e300721c2a00ecc27015e14840a6823504220a2402982c3004e040c17182d9003a2e4a013c77105d6008c013828706ae01c2029c521129a0534144823505c60074385403b8cfa00ec5ce80d91989013e33e803b1989012616c82e3108219f401d8106803b0b64171801d007100ee12582ce807300ec01c804f012900e60a4803b007205340248095096a0dd41ee805900fe031406340498292053401c84b509ea00ec03f823500e602541ba80a507ba228c0f8805913ee004c232843d0eaa13f40a28c3b0e66079a01cc0390077) (q (ReplayFast.packedGroup 6 0x245401685a707d6061c0c2801304fa200c07b82b304ee0b8a07dc03100ee06ac00f80030a9615b4206833903fa13740e081630736235c0ba858301f60db415a88f281f715b4206805d02c615c40fe80fb1c5a3a0c0f282e3020a12b400c86be82eb00c40d5801f00ee152c2b6840d0382058c46b839b079e15c40fe80fb06720fac26e886102fa074c7168e8303ca09bc12b82e30e6e1d9c15f817482fb15b4071817d05ca1a9c0938737066e206a0e0c2d7055501de13a8076835709d42c683c90ace152c03bc3e91a0e011c16a4067899e055a00fc07700ce007c018406780620f1c1e781630b062ca40718e2d00ce097c50c814b803200e2033c03100ce04f60b1808c81c707d452a406780ee007e0f8801f06ee0de4594807912fa00d64fa81568063019c01a80e300620b6c6fb8e4d165200fc4278857080e17d40348b1a80a70a8c407403181c60d9c07180351c9a019c01882c11bee049c45a80528063038c01a8e4d00ce00c46fb835d024e16b40648052806300d40718031030a1b6429f81e5072e3a0c20640e3806a019c0188df71c9a038c0d58dd71d5a0b3416c8148825326f40b740e38062038c08583b281c70b3c01a800305c60b940718491025e051c0b781090251038e01a8e4d00ce00c40f882e31c9a08a46fb8dd706f6052c1a780c900a6240c12b403580ce37dc0d58dd71d5a038c03a89d505c60dec0a5834f0069038e0d581270062019c09e8df704ea01d44ea82a108d6038c24181d108420d9c45a8a0c835700c4033807503e100d6064803482970d341bd413d9bee1bdc5b58b39021621041398e47023e11ec1dc83c51601019e2c685a90ace00c46b08007001e3a4c3d58df704ea019c1058339081a08042d58563007e0c2c06f813d02960eea033c0671bee04861f285ea806338fc0184035941a1082018c03504ea00c407c8573090e01e403e836e81f314946fb829081bf2dac6eb835a806337dc13a83fb0ad60434018807d020e1cd46eb82ff060e1a2c34483010e460b4407c40318a4a37dc086846b0b76075c2e28e4700621d340904031878214941df892b006100d62928df702060c342dd83fb0b8a15ac0eb80df006a061424389ed00fa09542c882fb0356070459c8841052a071a06fcdf70a4a2eb423580df08e90c363138337109d03665d680d908d50bfe292807d0972121c1508482838f31ac0d386f0838306ac17d83bf03821bc20d5c1c703550bee56481c7193d0be62358bad0b8e187419942f1867e2072155c78b03e109ae155826b026a070448c41b5836a3a2400b81b703722b720dac1b5155e005c0e08c12836b0bc457581b515a50bc60d98de885c30d640b1818882d70f740b541f99b7e07e474142c1824e38a20e3c1c715b60f0c64a429f84ea09841cd854b001e0fa4513428d851a182c30d8ca4851b325c3028c9a823f391c08f847b163e31d40d08c4084db11140a3417590ee0264358881a80670c84281816f09620cd44ae803302ea0baa129c08d02dd091e281815683ab07541238ba1074a2e8a123c3ab076e2e7a0eaca99152e0e7c54a411d887e04720cbc1f104a60d6209fc08d015e17542f388ec81a7006404a84b10071009644982c1004a05bc20480ad0ca60bc42338cc301a62d4a09bc4191721020e20a841b1725006602082e102c6020c00c82bb063202542f085dd177621043ec8a0d083a04fc6878727026e1fb4407881f0ffa215471a829e826f08143f6887b103d020e04a808d02c605fa00cc041003101866f5820680330aec5dd80830032023416c40198576188c5dd8083026e0c642fe8061032e0b8c5eb8bd102de0a3414983d307b22f3454f80e10aae00641f88bc306e2095c3988bd903aa290a0cbc08d010707cc60c8d7680c301840f98629007e35da030c62305f6023417c8247022e0c6431182bb0b462eec0cb85a1012a09d40bf83391a0e0f641e68e5b02de020c2a5806104da267a17dc3190191091e311824705f30f4c17042f188ce2e6a136c543088609b43cb845885c305fc04a42c58cca0442161c50302dd0af667d811c8533101406842739c8e09cc1e2811e84f3125413c429587820e0c1df847b15510486235812108410a461f2846a817b03fc50c80bc85170b3c145412181a6035c09040ed81da0cfa13cc8ad1565062e28180b882db062c56c81bb192d044e089816d1545044e0898bdf07862f72132c1111b6e0c8c1324277869204da139caa715420ee45544229858607c2100c3e907d6152c1c8801283f303240fc8347049e072426c41f9819238a44748325049e07241008003061a16ec1a38977045107ce1678163052506a64f682f6831306240d48cb1078632d20d4c3b1075632f20b6caa907522a92096c0450071041e03e8107090e0b14096810b091a01a41f28b0f000211ac0dc82b70311050612f896f04b904b603e812d097103c60788cf7163e0eac675412d825a041c162807d035205b40a0812700da377c38c4141906e05040b741a9891e01f42ff89bb0d5205bc17182fb05e20bac263827882db01f408382c5025a05b46ef8bb50d2e033c4db819b807e18b20b6c1270283057c067c2e305b2033a096c07d020e00bc1c085431b6a26cc1fe83650216123c09682ff052904b603e8107090e0d944c689b307fa00bc1c0853f1b421714265810b025a) (ReplayFast.packedGroup 6 0x14ec00a824f00ce01aa016c01f002a00dc6ec809700ea0f6c499815306ee2104016869900f200d201bc015006e055c15d824b002a00dc03a815706ce140c0b780d304bd00de00a8367006d01ae16a81e5148d012e26e8091067100de171801512b6012c0c8803680970b941718263069a01d40b183d50096097c18c8cfb0cf22424206404b9a2a27b469f4037802a00dc17185450a7e1e5c00a895b05ca098c1a6807507aa008c16a84db009e161a01bc2e304ce0d3403a869506e602e40b780d3028100a6116834d02e5006e13a81f2802b00540148504802b01d400f807107b6058c0468015081a008c3be81530459005600d8081006e0d4c00a82f50455005600f807100ea0f6c00d8081009a104c30982e3053a0cec3be82d500fe01dc01b80b30f3e01f410683ef029a15a44b3864f0aea2864039806b002a008439680cb0136068c0c6804b1921026e624841518a5020600d822c80ef0b940f3401b80a21e2c16a84cf0036020403a807100ed0206028879f08260204365822f0406393a040c15302120b8c1a682b709ad006e028878b05aa136c0a980090f3e104c00d8075003e01c41ed816300fa0e24112822700ee020417188f303220cbc045ccfb05dd020626d82970ad2259c539864f0b26280416c8a1902d212ec073407784e2139c42740718a7601c403b822d0dc2163c1a6827a80ef1df416a84cf00ba01d2038c0750ac2055402ec3d902ad012610880cc806f01fc6884031845a0d341158303039e347445c402d855e00b40dc81ad17de1d245f5402d805a08fc0cf8c6f08f2319a016cc37184611e45de401f80620124016803700ba007c0388525078e055c167816711ae0d52038c031071602340188049005a00dc02e8525003e16541c783790b2201dc03885e902ed01c613a846904620204009807104be2eb417c81db08e901de0188049078e00b403b803480e3340406c8071041209740b780ab13d20b7a040c1770662243203bc0490a4a00c4016803700ba007c2ca8d0101b20e3c1bc8c6506ea09d4182807704de0cc4175808102460b92040c0110396085c3b5809b0cca088c0644077806201241e3806f848e05ba024c031005a00dc02e801f05aa369c26784db00de055c2ca83cf0092051417182e50a7a027a037c031005a103401b805d003e27b4037835f079e01240a2817680df09d40f9858280d7097c1ce8193002a068c623405d8b1a0f2471b840c806f00b4018803707920f341af4037805a00c401b837700be0e2c2ca805c80bf09d42a583e900dd01760188115006e149400f8d0105ca0b8c150837506ee00b41e383130c9e0de413a805d13ea11a414f8591071e3a3c0b7834f02560dea02ec031022a00dc292801f1a020b8c172826301b20a841ba8377005a0f1c189864f06f20fec67d8591071e0174008844505d2140c18a837b11720bf4045405d9a020b9406c82a100263a3c02e82c305d1017617180f501e60bcc0a6403780620454016801f04ea0b546d3840d09b60fac67d8e6b0b220e3c02e8d0105ca048c68082e303e201f40b7834f06f604ac01b82c50c5607ac1aa405d85aa133c1e78156805b077c01680fb00ba07c4202862280bb01dc08f805f04ae00c401680fb003e01f40b185830542340406c82e305ca188c00c83c702c60d341318a1900ba160c13a83ff19f616441c788b91b6a020426f8c7f0a0636ac119405d8b06193c71c84ad07360174168405f8062047c07d8077003e017c0b1858302e9017e01680fb03e21014313402d8062007c03b80fb023e01ac12f802d02c6160c04f402d806203ec00f8077023e01ac0f883fd06ee04ec12f81b504ea05dc0b3858300be16544308e8102c200b445484d31b7e362c0b7417784be05d60c98bac80d70f2c1e7806a823f077c01880fb022a007c08f81630b0634040a2c367013d047e07d8077003e00c40f8837506ee1014173864f033607c420282e704ea07940938e8302ae07cc0b38d45108208ec1d682310302047a08bc275022d03ee01883c90b1a09d407d81178a96341c2e685a481f70f341e480f78ac20bda03bc03100ee03dc2c683cd035103de0ef8077003e00c40f881630b06276c06c8d010542027c1b381e903ee23cc12e409f85f2213a03bc09f014a00c413a8525078e0ddc1e483fd005a160c03b80d9843e1ce448c81a113c901de018837700ee0e3c493854a80ef149400f8031079209d4052809f078e0ddc1fe802d0b063404053801300ee13342818145084237bc06c407780620f1c0ab402d859e36441c682610e01007e016801f1d3a101401881ab0619007e01689b500620ddc03b838f003d01de13a854b13da3a7a00fc02d006206ac00f8379078e319401a89b509de11b4001890103de26f403b8345077901de1ae82e2805b00c40d5801f01f60e3c016841303e100b629f838b071e00b402382d507d61ecc2ca859100ee000c0bb838504ea0f3c07b88f11c5a09f41418123022e01b408a85ec822f128416a84cf062e16ec0eb853f05c60a040828a190c5608d412b884111e622e428981c5022e05d41a0888a82eb05d40f1831103c2024c18f885e82eb1c34389874f0dea11fc25f843918662192082c36b060903de02382d507d613542dd81d701c603dc17282e302f624041598707002503de32280c701a100b63d9840d0672))) (q (ReplayFast.packedGroup 6 0xae68c805301e10096022848703ca009424989b71c3a01b2012c4870e060992011c10b0046097412f8191124e152c2b7803d0259008603e8487003a005400f8021007e008c0128623005300fc2f084e319f5009613c846b075610541d48b1a80470b641718188804318ac00ec07d002a007c0148021005a008c093803f0056398471e8e290b1e16bc2f58419004a0072015c021004600fc0168029002a007c0158cfb055a011a015c015003e0084011802d007e054403e80bd01de3a540f2812700520e8c2068339006a1a4c0fc83eb06ba075404c88f7015200ac0248c7f045d012605a816480470084016810b059e01f4014801f0046398471e8e710b1e162c024862109e20eec24f82e305ca04bc084816e8093008401680231c7a163c01480150241008e010802d02160b3c0148015003e008c0a88047055a33ec48a803505c60ae403d849e808f05442f5804707560edc0d38c60808f011c559819d1589011e20a839f15f900d614d804d037a06c4000839f1565008e0108023063200b403e80bd0c42132c01c4023804200b403e80bd0046188412b840d0996029c1e84023804200b400a801f02a23a8c44140218b56100401a8013000a0b8c01480150042213c01182b9055a38dc1a540238026005421685ea804316ac01a800505c619646c485ab02c600d44208013000a00a400a801f0042008c00085eb036601ec5e3847d1919008e216884e804316ac01a800505ca100400980230052005400f881d048207642f5802104222b8420a8ad6806b04f42d54029809616ac0b18029011a004a014c04b046e00a400a80350092213c1268244806b012c2d58237080200a4023805d03ae005401a806700420842033c6450432034202ec04b0b56058c11b8029006a0234039404b8052159c03e8015003e00b41d1810b090e1c8402385e10c420b3c0a882d50306061426a849f0326049c1fa8dde805301f42dd80291b7614540168e6c805316ec31484010b56058c0468028805b0f4c01640498ace000c00a81d707460f4c016840d046e1e9c6dd8df1134204640f6805d006a09340b184bb0cd600a201ac84f006a075c2fe804900ce012c2168c9880cf005459485ab02c60234002404b8ada005400f804b030626d44788213020a38da025c5e9009616ac0b1808d03de207402ec2db0849012e0238b4501ba325a024c035035e186c6254035803e005456b8ae1082a2b62014c155000a0b941718bbb05e1008e26e8363067100860098015000a0b94171834d0206098c68a801f0426008c20689a10bd608340b5829d07de01cc09a81dd00421cb4065811b109e068430b8c508047001417282e3069a00540098263003e084c2b08e3700521e9c168815f006100760b881348027001417182e504c6005413a825d04be0d3400987630b0e005c26d82d503f60ce200bc25d069a098c2c384d101b210041494005802a0074002825d04be004c00b837906ee00d40ff8022806b09741a6825f0b4a05042c582cd051e02840b740239a02036429c846c802f0074002825d04be004c427801501c610b44f94013869a08840c8818f124e085c4f6854b074e0ddc052804b0672004c26d8268800b008c00e8015003e00d40028191031e04cc0248237009a005c427404d83660384000404984261ddc0da4017846e38dc31b8017036e367c63e4005869a2ca410380050456159c2c5861e806b008c00e8015006a2ca438582070ace16942a2858b0092098c6ba82c9069e038406b884f019217dc5c64049840e2ca44498df101b500d600e8015003e083c01a81d91b02389c00780070092224c06a404984c6361c732832d021d00d6011801d002a007c1098a29036a00d4108884f02d2195c06e80e8806b26d423681ed014e0ef2011c01d002a007c011884f112600d412e825f0092122c3b185388093248c4908538806b00d4024870b01d22b6411b857c809310543078ad6806b2b840d881bf034a2af458d8237159d008e00a801f15ce008c572401d803a097c16c8015003e00d45728cb11972213c3038601196a32dc0fa86d1181a068462a4035909e00d416c842d198100d6427801d04ba0b6400a8035010617d4110822310ae10ac6f189f2806b182c4274023882a2bba00ec2d9003a007c63d8c7d082a320a00ac0230a06055c00a807507b200dc03a83d900460054093825d04220a3442740238046005403a8035006f04544ed82a6806b14ec01640238046005401a884f04a6079412e8211051900d603a853b04ea0f640ca803507b2008c0ab82bb015e1e9c1528015003e2104523825903ca012201ac3d90a7603da016c5a10b46045a012c6c9033a0d845bf841918d1008e011816300e9008e1678156802b09d403a81f3002a01d4011850306a60094093814f01720a1c1b98379081a00b418c85dd007100b612f87ad075d0096011850300ea01743be801500ea1a541bc82d509b601343cf8317099208741108023006e376434083530286007c0938041004a14fc2cb867d058e29cc1948038804b05740454023815a023400a8075005a0f646ec8097006e007c01280230f16054c0338623063233ec2cb896b17ea19f2012c01500ea00b41ea807d006e10340b780a104be009467d85dd02120cb40a9896b06fd00b600a802d0a7600d41af82cb05ed019e0e1825e806b) (q (ReplayFast.packedGroup 6 0x345c4400383ca000a000c00510820044007817900021fb412681e5001221a40038343067a0c3a004c42d03ca02d468d87c880030564000820d016e032400480950036002c03a83a30c2201a454d4009802a0252000c1590002150c2a488ed0012229435888a680230044002c0051082005c00cc0410005005e007809500061f6402282050f5a25a46878727103e1fb443d823d026202c43fe4005801e02543d681e5024e0b9c2dd87c90fda1f64124831d0126001c17687a8800700140014015800a04fa009c0050741004600286be801f0014427400d800a096a005c0050b550026051892c800f09244ec4005800a00fc04a8ea3000a0254046801b00ea00fc1f2800715b2090c3f64007800a0254046801b00d1001600c8015000e0014171834d05ca007c344864d01da0cfc50c836b065e172c36081010ec60fb4479821d05860aa413f86891c02062c0b74005800e005418c80090286140c1a982890022002c16c826300321a2413f82a9064203b450c832f0a8e02246da80048017005418c8039001a018c00880070012140c144801506a6050c005868904fe0aa4076833f1432172c2a386c1001e02fc68083ed12fa270426f400f8b060884009400d802a002c00b801f0bfa003c0068aeb15ce007457784190aee2a4c1108d01133a0434541804315c500760058622801b002c31180070012140c144801f1bb225cc00a800b0022005c3d08297001a25941848415003a197403783211bf900766068cb503463152006c01500120d4c02882210316004c0068582802f094431540118022001c00485030512007c08888930016005404a80171c5a03f45d58a9d03762eca008c0070012140c144800b002a02540ab83d50022005e12886a68023025400f8a47081a16ec2ee885510761f242388804801b001c0b1812f0eae002c00385f306b1002e003801f001a0f34005400d803e05bc006800f8c52138400c400d801a057c28180070512050c2d185a1002a0884310801904fe0c8406180ed099634dc1e9854905ca18d41638e13013a1032006c015063200e400385a1002203b41728012801701bc04a4007803e005403a800702de0d4c005800d02d638f42c7815b045a0054003800b003e05bc1a9800d00ea05ac0af80c1001e21042c5858f003a0cac16c80ea801f15941ab828b0936162c011400d8f56358402c818a8017007c0b78075000e140c0ab8196800f007c0b7800b0216001c0af812f002d001e003801506a6062c006800f0c42006403e84cb067e03fa007c0750016005418c862904561584181872100420dec062862f01c90036032858f12ea18a2003c01506a6041c0c58007044218aa003c007001601d410989b50521002e003810b00ea00546fb8dd7091a00241a9818b003a0cac06082d91ac205244da80f88013007c0b74007803e005412881c9004a003c0058009000e0054128807d001a35bc11c802f1429003600a825100ea0032007c01504a201f403a83df001b009c0a8400782160b3c00f8015001a003c003816f199a134a012c13902dd007e00f80948047135408e4021802a0b4c6e582d8803f12c400cc015063200e200ac095002a006401c801905ba1774696401d85c60d3c1bd40158082005200cc127002b00540b78095096200e400a8d7701920aec00c82930216011400b80df0635005e16c82e30025005604680c9012a006c03a83e5141a01a454c400180020252009c0131962020c6604013807604dc65c40118b4203b44494005869e129429640038d72213a000c01f002a00040018011002e083c0b583590aca0de42d281d9000a004c471801d02060b8c01089b5004600c4047402385c6140c1a7837b02560494097826c80430b8c7048021069e1cec653837a804303240e180d0802f0054000801f06b216ac008c0030002005400f8011002d00761728060802f0d640b5817f006600e2008c001048e09d40f98001003e05fc001801105b20b8c10d40118002005400f83590b4205ac2b2805f041e000c0088a191c86055c0b78e5b065a274c1fb40118002055c00a801f000205ac1bc83e10006224c172817f06b2168433c856500be0ff415e884102de03ac4e9805b04ae081a001c08d059e055c000c015003e0074109800102c60234000801d002a000c0088013002e008404f81291369008600a80110002004c00282e3104e0ddc001898f1b12207417282b10042032403e82750532030a010c2630322129c197881c802f0004008800505c60b9400a801d00260ddc70387b3050a027c4138d89042a2072008c003003a005400f8011002e340406c82a102de09e423582e305ca0cb420b84210192205c10e862a802300044da82dd0295000e0008003003200444da82dd0071004600080030032004400bc01d0c56005401b86230442101401480ce8023007400a8d01009e0b92001c5030286000400a801d003e06640b18275000a004c17182e5069e005c05c8011000626d40e684728007000c04f899b00ae3624063881d065e02ea001c00304d50046281814300fa00440438085088a137c477826a802f140c03e80151b6a0adc0958103028d000600a801d00fa121c00b83e502da000200bc02100fa121c00e8015003e09d40118d0105420d9c171801705c9008e0838113021601f4011836705c2009401589050869) (ReplayFast.packedGroup 1 0x211bc046801902de09bc3ec800f000211bc0098003085a079405a831900aa032404a83190f5a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23395 : (runProg 6 (evenMask 217) (s23395,get4 s23395 0) p23395).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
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
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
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
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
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
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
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
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h12 h20 h60 h64 h72 h76 h80 h84 h103 h104 h119 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u17 := (R (R (R (R Z4109 u12 12) u60 60) u76 76) u124 124)
  have u81 := (R (R (R (R Z4110 u12 12) u60 60) u76 76) u124 124)
  have u33 := (R (R (R (R Z4111 u12 12) u60 60) u76 76) u124 124)
  have u97 := (R (R (R (R Z4112 u12 12) u60 60) u76 76) u124 124)
  have u8 := (R (R (R (R (R Z4748 u12 12) u60 60) u72 72) u76 76) u124 124)
  have u39 := (R (R (R (R (R Z5033 u12 12) u60 60) u76 76) u103 103) u124 124)
  have good : Claims4 f s23395 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4978 u12 12) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1142,Z6466,Z1142,Z1142⟩,⟨Z1967,Z7505,Z1967,Z1967⟩,Z2843⟩,⟨⟨(R u65 Z226 65),(R (R Z5310 u60 60) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1337,Z6719,Z1337,Z1337⟩,⟨Z2212,Z7638,Z2212,Z2212⟩,(R Z3050 u124 124)⟩,⟨⟨(R Z482 u12 12),Z5956,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u93 Z1492 93),Z6846,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2362 109),Z7835,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3465⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z6160,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R Z1762 u97 97),(R Z7099 u104 104),(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u49 Z2587 49),Z3811⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5010 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1180,(R Z6504 u104 104),Z1180,Z1180⟩,⟨(R u39 Z2032 39),Z7532,(R u39 Z2032 39),(R u39 Z2032 39)⟩,Z2879⟩,⟨⟨Z290,Z5571,Z290,Z290⟩,⟨Z1368,Z6769,Z1368,Z1368⟩,⟨Z2242,Z7671,Z2242,Z2242⟩,Z3209⟩,⟨⟨(R Z536 u12 12),(R Z5998 u104 104),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1510 29),Z6876,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u109 Z2411 109),Z3591⟩,⟨⟨(R u20 Z992 20),(R Z6278 u119 119),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1820,(R Z7129 u104 104),Z1820,Z1820⟩,Z2660,Z3854⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R (R Z5044 u12 12) u60 60) u76 76) u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u8 Z1209 8),Z6576,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u109 Z2122 109),Z7555,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2965⟩,⟨⟨Z343,(R (R Z5722 u60 60) u124 124),Z343,Z343⟩,⟨Z1404,Z6806,Z1404,Z1404⟩,⟨(R u45 Z2312 45),(R (R Z7708 u104 104) u119 119),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u64 Z3280 64)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6050,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1568 29),Z6971,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2507 113),Z3651⟩,⟨⟨(R u20 Z1008 20),Z6380,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1836,Z7326,Z1836,Z1836⟩,Z2754,(R (R Z4910 u12 12) u76 76)⟩⟩,⟨⟨⟨Z139,Z5158,Z139,Z139⟩,⟨(R u29 Z1255 29),(R Z6624 u104 104),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2182,Z7588,Z2182,Z2182⟩,(R Z3020 u60 60)⟩,⟨⟨(R u8 Z372 8),(R (R Z5811 u60 60) u124 124),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R Z6825 u119 119),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2330 45),(R Z7769 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3413⟩,⟨⟨(R u80 Z757 80),Z6114,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1643,(R Z7060 u104 104),Z1643,Z1643⟩,(R u113 Z2549 113),Z3730⟩,⟨⟨Z1117,Z6424,Z1117,Z1117⟩,⟨Z1868,(R Z7371 u104 104),Z1868,Z1868⟩,Z2776,(R (R Z4953 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4991 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1146,Z6472,Z1146,Z1146⟩,⟨(R Z1971 u104 104),Z7509,(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2847⟩,⟨⟨(R u65 Z239 65),Z5460,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1347,Z6725,Z1347,Z1347⟩,⟨Z2222,(R Z7644 u104 104),Z2222,Z2222⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z502,Z5974,Z502,Z502⟩,⟨(R u93 Z1496 93),Z6853,(R u93 Z1496 93),(R u93 Z1496 93)⟩,Z2382,Z3505⟩,⟨⟨(R Z934 u81 81),Z6190,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1789 u33 33),(R Z7110 u104 104),(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u49 Z2591 49),Z3820⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z5018 u12 12) u60 60) u76 76) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1195,Z6512,Z1195,Z1195⟩,⟨(R u39 Z2038 39),Z7536,(R u39 Z2038 39),(R u39 Z2038 39)⟩,(R (R (R Z2890 u104 104) u119 119) u128 128)⟩,⟨⟨(R Z294 u72 72),(R (R Z5605 u60 60) u124 124),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1380,Z6773,Z1380,Z1380⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z7683 u119 119),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,(R (R Z3259 u119 119) u128 128)⟩,⟨⟨Z554,Z6006,Z554,Z554⟩,⟨(R u93 Z1530 93),Z6889,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u109 Z2424 109),Z3615⟩,⟨⟨(R u20 Z996 20),Z6356,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1824,Z7203,Z1824,Z1824⟩,(R (R Z2678 u84 84) u124 124),Z3866⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R (R Z5048 u12 12) u60 60) u76 76) u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u8 Z1217 8),Z6584,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2138,Z7569,Z2138,Z2138⟩,Z2979⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z5742,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1408,Z6811,Z1408,Z1408⟩,⟨(R u109 Z2316 109),Z7716,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3317⟩,⟨⟨Z671,Z6058,Z671,Z671⟩,⟨(R u93 Z1582 93),Z6982,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2515 113),Z3677⟩,⟨⟨(R u93 Z1070 93),Z6394,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1847,Z7336,Z1847,Z1847⟩,Z2760,(R (R (R (R Z4918 u12 12) u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u20 (R u8 Z160 8) 20),(R (R Z5190 u60 60) u124 124),(R u20 (R u8 Z160 8) 20),(R u20 (R u8 Z160 8) 20)⟩,⟨(R u93 Z1292 93),(R Z6658 u119 119),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2186,(R Z7601 u119 119),Z2186,Z2186⟩,(R Z3024 u60 60)⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R Z5847 u60 60) u124 124),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u29 Z1471 29),Z6832,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2334 45),Z7776,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3427⟩,⟨⟨(R u80 Z807 80),Z6122,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R Z1654 u128 128),Z7084,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u113 Z2553 113),Z3741⟩,⟨⟨Z1124,(R Z6434 u119 119),Z1124,Z1124⟩,⟨(R u109 Z1905 109),Z7490,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2780,(R (R Z4960 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5000 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1155,(R Z6480 u119 119),Z1155,Z1155⟩,⟨Z1975,Z7515,Z1975,Z1975⟩,(R u64 Z2851 64)⟩,⟨⟨Z256,(R (R Z5503 u60 60) u124 124),Z256,Z256⟩,⟨Z1354,Z6736,Z1354,Z1354⟩,⟨Z2230,Z7654,Z2230,Z2230⟩,Z3158⟩,⟨⟨(R Z508 u76 76),Z5982,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1502 29),(R Z6858 u104 104),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u45 Z2386 45),Z3531⟩,⟨⟨Z980,(R Z6220 u119 119),Z980,Z980⟩,⟨Z1811,Z7119,Z1811,Z1811⟩,(R u113 Z2615 113),Z3825⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R (R Z5026 u12 12) u60 60) u76 76) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1199 u119 119),Z6524,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u8 Z2045 8),(R (R Z7542 u104 104) u119 119),(R u8 Z2045 8),(R u8 Z2045 8)⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z299 u72 72),(R (R Z5650 u60 60) u124 124),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1391,Z6796,Z1391,Z1391⟩,⟨Z2270,(R Z7697 u104 104),Z2270,Z2270⟩,(R u64 Z3266 64)⟩,⟨⟨Z558,(R Z6016 u119 119),Z558,Z558⟩,⟨(R u93 Z1534 93),Z6895,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u80 Z2468 80),Z3635⟩,⟨⟨(R u20 Z1000 20),Z6366,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1828,(R Z7211 u119 119),Z1828,Z1828⟩,(R u49 Z2682 49),Z3879⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5052 u12 12) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1231,Z6596,Z1231,Z1231⟩,⟨Z2156,Z7573,Z2156,Z2156⟩,(R Z2994 u124 124)⟩,⟨⟨(R u8 Z356 8),(R (R Z5758 u60 60) u124 124),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1412,Z6815,Z1412,Z1412⟩,⟨(R u109 Z2320 109),(R Z7733 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3326⟩,⟨⟨(R u80 Z709 80),(R Z6072 u104 104),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1592 93),(R Z6988 u119 119),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u49 Z2524 49),Z3688⟩,⟨⟨(R u93 Z1083 93),Z6408,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1854,(R Z7345 u104 104),Z1854,Z1854⟩,Z2768,(R (R Z4923 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z5231,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1307,Z6680,Z1307,Z1307⟩,⟨Z2191,Z7618,Z2191,Z2191⟩,Z3042⟩,⟨⟨(R u65 Z434 65),(R (R Z5861 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1484 93),Z6836,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2338 45),(R Z7801 u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3454⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z6136,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R Z1735 u33 33),Z7088,(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u113 Z2557 113),Z3763⟩,⟨⟨Z1131,Z6450,Z1131,Z1131⟩,⟨Z1936,Z7495,Z1936,Z1936⟩,Z2785,(R (R Z4965 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5005 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1172,Z6494,Z1172,Z1172⟩,⟨(R u39 Z1987 39),Z7522,(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z2856⟩,⟨⟨Z267,Z5537,Z267,Z267⟩,⟨Z1358,(R Z6740 u104 104),Z1358,Z1358⟩,⟨Z2238,(R Z7662 u104 104),Z2238,Z2238⟩,(R Z3205 u128 128)⟩,⟨⟨Z528,Z5990,Z528,Z528⟩,⟨(R u29 Z1506 29),Z6869,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u45 (R u39 Z2396 39) 45),Z3543⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z6246,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R Z1815 u97 97),(R Z7124 u119 119),(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2628,Z3848⟩⟩,⟨⟨⟨Z88,(R (R Z5037 u12 12) u76 76),Z88,Z88⟩,⟨Z1203,Z6548,Z1203,Z1203⟩,⟨(R u45 Z2084 45),(R Z7548 u119 119),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u113 Z2933 113)⟩,⟨⟨Z314,(R (R Z5695 u60 60) u124 124),Z314,Z314⟩,⟨Z1395,Z6800,Z1395,Z1395⟩,⟨(R (R Z2292 u76 76) u124 124),(R Z7701 u119 119),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,(R u64 Z3273 64)⟩,⟨⟨(R Z562 u76 76),Z6030,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1557 29),Z6949,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u49 Z2492 49),Z3644⟩,⟨⟨(R u20 Z1004 20),(R Z6371 u104 104),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1832,Z7309,Z1832,Z1832⟩,(R Z2731 u119 119),(R (R Z4906 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5056 u12 12) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1250 u72 72) u84 84),(R Z6610 u104 104),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2174,Z7581,Z2174,Z2174⟩,Z2999⟩,⟨⟨(R u8 Z363 8),(R (R Z5786 u60 60) u124 124),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u20 Z1418 20),(R Z6821 u104 104),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2324 109),(R Z7741 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3339⟩,⟨⟨Z724,Z6084,Z724,Z724⟩,⟨Z1606,Z7042,Z1606,Z1606⟩,(R u49 Z2529 49),Z3725⟩,⟨⟨Z1108,Z6416,Z1108,Z1108⟩,⟨Z1864,(R Z7349 u119 119),Z1864,Z1864⟩,Z2772,(R (R (R (R Z4934 u12 12) u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5244 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1327,(R Z6696 u119 119),Z1327,Z1327⟩,⟨Z2198,Z7633,Z2198,Z2198⟩,(R Z3046 u124 124)⟩,⟨⟨Z459,(R (R Z5869 u60 60) u124 124),Z459,Z459⟩,⟨(R u93 Z1488 93),Z6841,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2358 109),(R (R Z7808 u104 104) u119 119),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3460⟩,⟨⟨(R u20 Z894 20),Z6148,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1751,Z7093,Z1751,Z1751⟩,(R u49 Z2577 49),Z3793⟩,⟨⟨Z1136,Z6458,Z1136,Z1136⟩,⟨Z1948,Z7501,Z1948,Z1948⟩,(R u39 Z2807 39),(R (R Z4970 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4981 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1143,Z6467,Z1143,Z1143⟩,⟨Z1968,Z7506,Z1968,Z1968⟩,Z2844⟩,⟨⟨(R u65 Z227 65),Z5420,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1344,Z6720,Z1344,Z1344⟩,⟨Z2217,(R Z7639 u119 119),Z2217,Z2217⟩,Z3051⟩,⟨⟨(R Z483 u12 12),Z5958,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1493 93),(R Z6848 u104 104),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2363 109),(R Z7844 u119 119),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3467⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z6180,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R Z1763 u97 97),Z7101,(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u49 Z2588 49),Z3813⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5011 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1182,Z6506,Z1182,Z1182⟩,⟨(R u39 Z2033 39),Z7533,(R u39 Z2033 39),(R u39 Z2033 39)⟩,(R (R (R Z2887 u104 104) u119 119) u128 128)⟩,⟨⟨Z291,(R (R Z5581 u60 60) u124 124),Z291,Z291⟩,⟨Z1370,Z6770,Z1370,Z1370⟩,⟨Z2243,Z7673,Z2243,Z2243⟩,Z3211⟩,⟨⟨(R Z537 u12 12),(R Z6000 u104 104),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1527 93),Z6885,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u109 Z2412 109),Z3596⟩,⟨⟨(R u20 Z993 20),Z6350,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1821,(R Z7137 u104 104),Z1821,Z1821⟩,Z2666,Z3856⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5045 u12 12) u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u20 (R u8 Z1213 8) 20),Z6578,(R u20 (R u8 Z1213 8) 20),(R u20 (R u8 Z1213 8) 20)⟩,⟨(R u109 Z2128 109),Z7559,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R Z2967 u60 60)⟩,⟨⟨(R Z347 u72 72),Z5734,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1405,Z6807,Z1405,Z1405⟩,⟨(R u109 Z2313 109),(R Z7709 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u64 Z3284 64)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6052,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1569 29),(R Z6974 u104 104),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2508 113),Z3671⟩,⟨⟨(R u20 Z1009 20),Z6382,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1837,Z7332,Z1837,Z1837⟩,Z2755,(R (R Z4912 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,(R (R Z5162 u60 60) u124 124),Z141,Z141⟩,⟨(R u93 Z1281 93),Z6636,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2183,Z7591,Z2183,Z2183⟩,(R Z3021 u60 60)⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z5812,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z6829,(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2331 45),(R Z7770 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3417⟩,⟨⟨(R u80 Z759 80),Z6116,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u80 Z1644 80),Z7061,(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R u113 Z2550 113),Z3732⟩,⟨⟨Z1118,Z6426,Z1118,Z1118⟩,⟨(R Z1869 u104 104),(R Z7375 u104 104),(R Z1869 u104 104),(R Z1869 u104 104)⟩,Z2777,(R (R Z4954 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4995 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1147,Z6474,Z1147,Z1147⟩,⟨(R Z1972 u104 104),Z7510,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u64 Z2848 64)⟩,⟨⟨Z244,(R (R Z5461 u60 60) u124 124),Z244,Z244⟩,⟨Z1348,Z6732,Z1348,Z1348⟩,⟨Z2223,Z7646,Z2223,Z2223⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z504,Z5976,Z504,Z504⟩,⟨(R u93 Z1497 93),Z6854,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u45 Z2383 45),Z3506⟩,⟨⟨(R u20 Z941 20),Z6192,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1799,Z7112,Z1799,Z1799⟩,(R u113 Z2603 113),Z3821⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5019 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1196 u119 119),Z6516,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨(R u39 (R u8 Z2039 8) 39),(R Z7539 u104 104),(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,(R (R (R Z2891 u104 104) u119 119) u128 128)⟩,⟨⟨(R Z295 u72 72),Z5621,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1383,Z6793,Z1383,Z1383⟩,⟨(R (R Z2267 u12 12) u60 60),Z7688,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,(R Z3260 u128 128)⟩,⟨⟨Z555,Z6008,Z555,Z555⟩,⟨(R u93 Z1531 93),Z6890,(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2435,Z3620⟩,⟨⟨(R u20 Z997 20),Z6358,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1825,Z7204,Z1825,Z1825⟩,(R (R Z2679 u84 84) u124 124),Z3868⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5049 u12 12) u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u20 (R u8 Z1218 8) 20),(R Z6586 u119 119),(R u20 (R u8 Z1218 8) 20),(R u20 (R u8 Z1218 8) 20)⟩,⟨Z2150,(R Z7570 u104 104),Z2150,Z2150⟩,Z2990⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z5747 u60 60) u124 124),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1409,Z6812,Z1409,Z1409⟩,⟨(R u109 Z2317 109),(R Z7719 u119 119),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3318⟩,⟨⟨(R Z694 u16 16),Z6060,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1583 93),Z6983,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3679⟩,⟨⟨(R u93 Z1076 93),Z6402,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1848,Z7341,Z1848,Z1848⟩,Z2762,(R (R Z4919 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z5219 u60 60) u124 124),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1293 93),(R Z6660 u119 119),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2187,(R Z7606 u104 104),Z2187,Z2187⟩,Z3037⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R (R Z5851 u60 60) u124 124),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u29 Z1472 29),Z6833,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2335 45),Z7785,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3430⟩,⟨⟨(R u80 Z813 80),Z6124,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1712,Z7085,Z1712,Z1712⟩,(R u113 Z2554 113),Z3756⟩,⟨⟨Z1125,(R Z6436 u119 119),Z1125,Z1125⟩,⟨(R u109 Z1906 109),Z7492,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2781,(R (R Z4962 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5001 u12 12) u76 76),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1158,Z6482,Z1158,Z1158⟩,⟨(R Z1976 u104 104),Z7516,(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z2852⟩,⟨⟨(R u8 Z261 8),(R (R Z5507 u60 60) u124 124),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1355,Z6737,Z1355,Z1355⟩,⟨Z2235,Z7658,Z2235,Z2235⟩,(R u64 Z3169 64)⟩,⟨⟨(R Z509 u76 76),Z5984,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1503 29),(R Z6860 u104 104),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u45 (R u39 Z2393 39) 45),Z3533⟩,⟨⟨Z982,Z6224,Z982,Z982⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z7120 u104 104),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u113 Z2616 113),Z3830⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5027 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1200 u119 119),Z6536,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨(R u8 Z2046 8),(R Z7543 u104 104),(R u8 Z2046 8),(R u8 Z2046 8)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u8 Z308 8),(R (R Z5651 u60 60) u124 124),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1392,Z6797,Z1392,Z1392⟩,⟨Z2273,Z7698,Z2273,Z2273⟩,(R u64 Z3267 64)⟩,⟨⟨(R Z559 u76 76),Z6020,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1535 93),Z6898,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R (R Z2482 u104 104) u128 128),Z3637⟩,⟨⟨(R u20 Z1001 20),Z6368,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1829,Z7242,Z1829,Z1829⟩,(R u113 Z2713 113),Z3881⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5053 u12 12) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1236,(R Z6604 u104 104),Z1236,Z1236⟩,⟨Z2159,(R Z7574 u119 119),Z2159,Z2159⟩,(R Z2995 u124 124)⟩,⟨⟨(R u8 Z357 8),Z5760,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1413,Z6818,Z1413,Z1413⟩,⟨(R u109 Z2321 109),Z7734,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3333⟩,⟨⟨(R u80 Z711 80),Z6078,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1593 93),Z6989,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2525 49),Z3715⟩,⟨⟨(R Z1091 u81 81),Z6410,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1858,Z7346,Z1858,Z1858⟩,Z2769,(R (R Z4926 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R Z5232 u60 60) u124 124),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1321,Z6682,Z1321,Z1321⟩,⟨Z2193,Z7620,Z2193,Z2193⟩,Z3043⟩,⟨⟨(R u65 Z441 65),(R (R Z5863 u60 60) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1485 93),Z6837,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2339 45),(R Z7803 u104 104),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3455⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z6138 u104 104),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R Z1736 u33 33),Z7089,(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u113 Z2558 113),Z3765⟩,⟨⟨Z1133,Z6452,Z1133,Z1133⟩,⟨Z1937,Z7496,Z1937,Z1937⟩,Z2789,(R (R Z4966 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5007 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1175,Z6498,Z1175,Z1175⟩,⟨(R u39 Z1996 39),(R Z7523 u104 104),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u64 Z2857 64)⟩,⟨⟨Z281,Z5538,Z281,Z281⟩,⟨Z1359,Z6742,Z1359,Z1359⟩,⟨Z2239,(R (R Z7663 u104 104) u119 119),Z2239,Z2239⟩,(R Z3206 u128 128)⟩,⟨⟨Z531,Z5992,Z531,Z531⟩,⟨(R u29 Z1507 29),(R Z6870 u119 119),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u45 (R u39 Z2397 39) 45),Z3564⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z6250,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R (R Z1817 u97 97) u103 103),Z7125,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u20 Z2644 20),Z3850⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R (R Z5039 u12 12) u60 60) u76 76) u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u8 Z1204 8),Z6552,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u109 Z2110 109),Z7552,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u39 Z315 39),(R (R Z5699 u60 60) u124 124),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1396,Z6801,Z1396,Z1396⟩,⟨(R (R Z2293 u76 76) u124 124),Z7703,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,(R u64 Z3274 64)⟩,⟨⟨(R Z563 u76 76),Z6032,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1564 29),Z6950,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2496 49),Z3645⟩,⟨⟨(R u20 Z1005 20),(R Z6372 u104 104),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1833,(R Z7312 u104 104),Z1833,Z1833⟩,Z2734,(R (R Z4907 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5070 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1251 u72 72),(R Z6612 u104 104),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2176,Z7582,Z2176,Z2176⟩,Z3011⟩,⟨⟨(R u8 Z365 8),(R (R Z5787 u60 60) u124 124),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u20 Z1424 20),Z6822,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2325 109),(R Z7742 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3393⟩,⟨⟨(R Z747 u16 16),(R Z6086 u119 119),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1627 u16 16),Z7054,(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u49 Z2530 49),Z3726⟩,⟨⟨Z1111,(R Z6418 u104 104),Z1111,Z1111⟩,⟨(R Z1865 u104 104),Z7351,(R Z1865 u104 104),(R Z1865 u104 104)⟩,Z2773,(R (R Z4935 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5252,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1330,Z6713,Z1330,Z1330⟩,⟨Z2199,Z7634,Z2199,Z2199⟩,(R Z3047 u124 124)⟩,⟨⟨Z469,(R (R Z5870 u60 60) u124 124),Z469,Z469⟩,⟨(R u93 Z1489 93),Z6842,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2359 109),(R Z7810 u104 104),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3462⟩,⟨⟨Z926,Z6150,Z926,Z926⟩,⟨(R Z1759 u97 97),Z7095,(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u49 Z2578 49),Z3794⟩,⟨⟨Z1137,Z6460,Z1137,Z1137⟩,⟨Z1956,Z7502,Z1956,Z1956⟩,Z2809,(R (R Z4975 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R (R Z4988 u12 12) u60 60) u76 76) u124 124),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1144,Z6468,Z1144,Z1144⟩,⟨Z1969,Z7507,Z1969,Z1969⟩,(R u64 Z2845 64)⟩,⟨⟨(R u65 Z232 65),Z5422,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1345,(R Z6723 u104 104),Z1345,Z1345⟩,⟨Z2219,Z7641,Z2219,Z2219⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z485 u12 12),Z5960,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u93 Z1494 93),Z6849,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u109 Z2364 109),Z3498⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z6182,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1765,(R Z7103 u119 119),Z1765,Z1765⟩,(R u49 Z2589 49),Z3816⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5012 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1186,Z6508,Z1186,Z1186⟩,⟨(R u39 (R u8 Z2034 8) 39),Z7534,(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,(R (R Z2888 u119 119) u128 128)⟩,⟨⟨Z292,(R (R Z5584 u60 60) u124 124),Z292,Z292⟩,⟨Z1374,(R Z6771 u104 104),Z1374,Z1374⟩,⟨Z2247,(R Z7674 u119 119),Z2247,Z2247⟩,(R u64 Z3216 64)⟩,⟨⟨Z550,Z6002,Z550,Z550⟩,⟨(R u93 Z1528 93),Z6887,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u109 Z2420 109),Z3613⟩,⟨⟨(R u20 Z994 20),Z6352,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1822,(R (R Z7148 u104 104) u119 119),Z1822,Z1822⟩,(R (R Z2676 u84 84) u124 124),Z3857⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5046 u12 12) u76 76),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z1214 20),Z6580,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R Z2133 u97 97),Z7567,(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R Z2970 u60 60)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z5735 u60 60) u124 124),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1406,Z6809,Z1406,Z1406⟩,⟨(R u109 Z2314 109),(R Z7710 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u64 (R Z3285 u60 60) 64)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6054,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1580 93),Z6976,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2511 113),Z3672⟩,⟨⟨Z1042,(R Z6386 u119 119),Z1042,Z1042⟩,⟨Z1838,Z7334,Z1838,Z1838⟩,Z2756,(R (R Z4915 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u20 (R u8 Z147 8) 20),(R (R Z5175 u60 60) u124 124),(R u20 (R u8 Z147 8) 20),(R u20 (R u8 Z147 8) 20)⟩,⟨(R u93 Z1286 93),(R Z6640 u119 119),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2184,(R Z7597 u104 104),Z2184,Z2184⟩,(R Z3022 u60 60)⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z5815 u60 60) u124 124),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),Z6830,(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2332 45),(R Z7773 u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3422⟩,⟨⟨Z776,Z6118,Z776,Z776⟩,⟨(R u80 Z1646 80),Z7082,(R u80 Z1646 80),(R u80 Z1646 80)⟩,(R u113 Z2551 113),Z3733⟩,⟨⟨Z1119,Z6428,Z1119,Z1119⟩,⟨(R Z1870 u104 104),Z7381,(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z2778,(R (R Z4955 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4996 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1148,Z6476,Z1148,Z1148⟩,⟨(R Z1973 u104 104),Z7513,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u64 Z2849 64)⟩,⟨⟨Z247,(R (R Z5478 u60 60) u124 124),Z247,Z247⟩,⟨Z1349,Z6734,Z1349,Z1349⟩,⟨Z2224,(R Z7652 u104 104),Z2224,Z2224⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z506 u76 76),Z5978,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1498 93),(R Z6856 u104 104),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u45 (R u39 Z2384 39) 45),Z3527⟩,⟨⟨(R Z962 u17 17),(R Z6204 u104 104),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1800,(R Z7114 u119 119),Z1800,Z1800⟩,(R u113 Z2604 113),Z3823⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5023 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1197 u119 119),(R Z6518 u119 119),(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨(R u39 (R u8 Z2040 8) 39),(R Z7540 u104 104),(R u39 (R u8 Z2040 8) 39),(R u39 (R u8 Z2040 8) 39)⟩,(R (R Z2892 u104 104) u128 128)⟩,⟨⟨(R Z296 u72 72),(R (R Z5635 u60 60) u124 124),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1388,Z6794,Z1388,Z1388⟩,⟨(R (R Z2268 u12 12) u60 60),(R Z7689 u104 104),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,(R (R Z3261 u119 119) u128 128)⟩,⟨⟨Z556,Z6012,Z556,Z556⟩,⟨(R u93 Z1532 93),Z6891,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u64 Z2452 64),Z3632⟩,⟨⟨(R u20 Z998 20),Z6360,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1826,Z7206,Z1826,Z1826⟩,(R (R Z2680 u84 84) u124 124),Z3875⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5050 u12 12) u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 (R u8 Z1220 8) 20),(R Z6588 u119 119),(R u20 (R u8 Z1220 8) 20),(R u20 (R u8 Z1220 8) 20)⟩,⟨Z2151,Z7571,Z2151,Z2151⟩,Z2991⟩,⟨⟨(R Z352 u103 103),(R (R Z5750 u60 60) u124 124),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1410,Z6813,Z1410,Z1410⟩,⟨(R u109 Z2318 109),Z7725,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3319⟩,⟨⟨(R Z695 u16 16),Z6068,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1590 93),(R Z6984 u104 104),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2522,Z3680⟩,⟨⟨(R u93 Z1077 93),Z6404,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1852,Z7343,Z1852,Z1852⟩,Z2763,(R (R Z4920 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z5224,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u93 Z1299 93),(R Z6674 u119 119),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2188,(R (R Z7608 u104 104) u119 119),Z2188,Z2188⟩,Z3038⟩,⟨⟨Z406,(R (R Z5854 u60 60) u124 124),Z406,Z406⟩,⟨(R u29 Z1474 29),Z6834,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2336 45),Z7789,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3451⟩,⟨⟨(R u80 Z819 80),Z6126,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R Z1733 u33 33),Z7086,(R Z1733 u33 33),(R Z1733 u33 33)⟩,(R u113 Z2555 113),Z3758⟩,⟨⟨Z1127,Z6440,Z1127,Z1127⟩,⟨(R (R Z1920 u97 97) u103 103),(R Z7493 u104 104),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,Z2782,(R (R (R (R Z4963 u12 12) u60 60) u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5002 u12 12) u76 76),Z35,Z35⟩,⟨Z1167,Z6486,Z1167,Z1167⟩,⟨(R u39 Z1983 39),Z7517,(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z2853⟩,⟨⟨(R u8 Z262 8),Z5526,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1356,Z6738,Z1356,Z1356⟩,⟨Z2236,(R Z7660 u104 104),Z2236,Z2236⟩,Z3183⟩,⟨⟨(R Z511 u76 76),Z5986,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1504 29),(R Z6861 u104 104),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u45 Z2394 45),Z3540⟩,⟨⟨(R (R Z983 u81 81) u84 84),Z6238,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R (R Z1813 u97 97) u103 103),Z7121,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u113 Z2617 113),Z3842⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5028 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1201,(R Z6540 u104 104),Z1201,Z1201⟩,⟨(R u8 Z2048 8),(R Z7544 u104 104),(R u8 Z2048 8),(R u8 Z2048 8)⟩,(R u113 Z2927 113)⟩,⟨⟨(R u39 (R u8 Z309 8) 39),(R (R Z5660 u60 60) u124 124),(R u39 (R u8 Z309 8) 39),(R u39 (R u8 Z309 8) 39)⟩,⟨Z1393,(R Z6798 u104 104),Z1393,Z1393⟩,⟨Z2279,Z7699,Z2279,Z2279⟩,(R u64 Z3268 64)⟩,⟨⟨(R Z560 u76 76),Z6022,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1536 93),Z6906,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u49 Z2490 49),Z3639⟩,⟨⟨(R u20 Z1002 20),(R Z6369 u104 104),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1830,Z7307,Z1830,Z1830⟩,(R u113 Z2714 113),Z3889⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R (R Z5054 u12 12) u60 60) u76 76) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1242,(R Z6606 u104 104),Z1242,Z1242⟩,⟨Z2164,Z7579,Z2164,Z2164⟩,(R Z2996 u124 124)⟩,⟨⟨(R u8 Z359 8),Z5768,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1414,Z6819,Z1414,Z1414⟩,⟨(R u109 Z2322 109),Z7735,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3335⟩,⟨⟨(R u80 Z712 80),Z6080,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1594 93),Z6990,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u49 Z2527 49),Z3716⟩,⟨⟨Z1095,Z6412,Z1095,Z1095⟩,⟨Z1859,Z7347,Z1859,Z1859⟩,Z2770,(R (R Z4928 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z5233,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1322,Z6684,Z1322,Z1322⟩,⟨Z2196,Z7621,Z2196,Z2196⟩,Z3044⟩,⟨⟨(R u65 Z447 65),(R (R Z5866 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1486 93),Z6839,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2356 109),(R (R Z7804 u104 104) u119 119),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3456⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z6140 u104 104),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨Z1749,(R Z7091 u119 119),Z1749,Z1749⟩,Z2575,Z3767⟩,⟨⟨Z1134,Z6454,Z1134,Z1134⟩,⟨Z1943,(R Z7497 u119 119),Z1943,Z1943⟩,(R u39 Z2795 39),(R (R Z4967 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z5008 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1177,Z6500,Z1177,Z1177⟩,⟨(R u39 Z1999 39),Z7525,(R u39 Z1999 39),(R u39 Z1999 39)⟩,Z2859⟩,⟨⟨Z282,Z5544,Z282,Z282⟩,⟨Z1360,Z6753,Z1360,Z1360⟩,⟨Z2240,(R Z7665 u104 104),Z2240,Z2240⟩,(R Z3207 u128 128)⟩,⟨⟨(R Z533 u12 12),Z5994,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1508 29),Z6871,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u45 Z2398 45),Z3566⟩,⟨⟨(R u20 Z990 20),Z6258,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1818,Z7126,Z1818,Z1818⟩,(R u20 Z2647 20),Z3852⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5040 u12 12) u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1205,(R Z6556 u119 119),Z1205,Z1205⟩,⟨(R u109 Z2116 109),(R Z7553 u119 119),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2942⟩,⟨⟨(R u39 Z320 39),(R (R Z5702 u60 60) u124 124),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1400,(R Z6802 u119 119),Z1400,Z1400⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z7706 u104 104),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,(R u64 Z3278 64)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6036,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1565 29),(R Z6951 u104 104),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3647⟩,⟨⟨(R u20 Z1006 20),Z6374,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1834,Z7314,Z1834,Z1834⟩,Z2742,(R (R Z4908 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5099 u60 60) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R Z6616 u104 104) u119 119),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2177,(R Z7584 u119 119),Z2177,Z2177⟩,Z3012⟩,⟨⟨(R u8 Z366 8),(R (R Z5799 u60 60) u124 124),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1440,Z6823,Z1440,Z1440⟩,⟨(R u109 Z2326 109),(R Z7745 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3395⟩,⟨⟨(R Z748 u16 16),(R Z6088 u119 119),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u80 Z1638 80),Z7055,(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u49 Z2531 49),Z3727⟩,⟨⟨Z1114,(R Z6420 u104 104),Z1114,Z1114⟩,⟨(R Z1866 u104 104),(R Z7362 u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z2774,(R (R Z4936 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z5282 u60 60) u124 124),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1335,Z6717,Z1335,Z1335⟩,⟨Z2209,(R Z7635 u104 104),Z2209,Z2209⟩,(R Z3048 u124 124)⟩,⟨⟨Z478,(R (R Z5872 u60 60) u124 124),Z478,Z478⟩,⟨(R u93 Z1490 93),(R Z6844 u119 119),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2360 109),(R (R Z7813 u104 104) u119 119),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3463⟩,⟨⟨Z927,(R Z6154 u119 119),Z927,Z927⟩,⟨(R Z1760 u97 97),Z7096,(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u49 Z2579 49),Z3799⟩,⟨⟨Z1138,(R Z6462 u104 104),Z1138,Z1138⟩,⟨Z1957,Z7503,Z1957,Z1957⟩,Z2840,(R (R (R (R Z4976 u12 12) u60 60) u76 76) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4989 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1145,Z6470,Z1145,Z1145⟩,⟨Z1970,(R Z7508 u119 119),Z1970,Z1970⟩,Z2846⟩,⟨⟨(R u65 Z233 65),Z5459,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1346,Z6724,Z1346,Z1346⟩,⟨Z2220,Z7643,Z2220,Z2220⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z491,Z5966,Z491,Z491⟩,⟨(R u93 Z1495 93),Z6850,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u109 Z2365 109),Z3500⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z6186,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R u39 Z1770 39),Z7107,(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u49 Z2590 49),Z3818⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5015 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1191,Z6510,Z1191,Z1191⟩,⟨(R u39 (R u8 Z2037 8) 39),(R Z7535 u119 119),(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,(R (R Z2889 u104 104) u119 119)⟩,⟨⟨Z293,(R (R Z5585 u60 60) u124 124),Z293,Z293⟩,⟨Z1377,Z6772,Z1377,Z1377⟩,⟨(R Z2263 u60 60),Z7680,(R Z2263 u60 60),(R Z2263 u60 60)⟩,(R (R Z3258 u119 119) u128 128)⟩,⟨⟨Z551,Z6004,Z551,Z551⟩,⟨(R u93 Z1529 93),Z6888,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u109 Z2421 109),Z3614⟩,⟨⟨(R u20 Z995 20),Z6354,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1823,Z7165,Z1823,Z1823⟩,(R Z2677 u84 84),Z3861⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5047 u12 12) u76 76),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u8 Z1215 8),Z6582,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2136,Z7568,Z2136,Z2136⟩,Z2978⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z5740 u60 60) u124 124),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1407,(R Z6810 u104 104),Z1407,Z1407⟩,⟨(R u109 Z2315 109),Z7712,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u64 (R Z3289 u60 60) 64)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6056,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1581 93),(R Z6978 u119 119),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2512 113),Z3675⟩,⟨⟨(R u29 Z1044 29),Z6392,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1846,(R Z7335 u104 104),Z1846,Z1846⟩,Z2757,(R (R Z4917 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u20 (R u8 Z153 8) 20),(R (R Z5187 u60 60) u124 124),(R u20 (R u8 Z153 8) 20),(R u20 (R u8 Z153 8) 20)⟩,⟨(R u93 Z1287 93),Z6656,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2185,Z7599,Z2185,Z2185⟩,(R Z3023 u60 60)⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z5839,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u29 Z1470 29),(R Z6831 u104 104),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2333 45),(R Z7774 u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3424⟩,⟨⟨(R u80 Z806 80),Z6120,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u80 Z1649 80),Z7083,(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u113 Z2552 113),Z3738⟩,⟨⟨Z1121,Z6432,Z1121,Z1121⟩,⟨(R u45 (R u39 Z1873 39) 45),Z7489,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,Z2779,(R (R Z4957 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z4999 u12 12) u60 60) u76 76) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1154,(R Z6478 u119 119),Z1154,Z1154⟩,⟨(R Z1974 u104 104),(R Z7514 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2850⟩,⟨⟨(R u8 Z251 8),Z5480,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1353,Z6735,Z1353,Z1353⟩,⟨Z2225,Z7653,Z2225,Z2225⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z507 u76 76),Z5980,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1499 93),(R Z6857 u104 104),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u45 Z2385 45),Z3528⟩,⟨⟨Z979,Z6216,Z979,Z979⟩,⟨Z1801,Z7118,Z1801,Z1801⟩,(R u113 Z2605 113),Z3824⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5025 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1198 u119 119),(R Z6520 u119 119),(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨(R u8 Z2043 8),(R Z7541 u104 104),(R u8 Z2043 8),(R u8 Z2043 8)⟩,Z2893⟩,⟨⟨(R Z297 u72 72),(R (R Z5647 u60 60) u124 124),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1390,Z6795,Z1390,Z1390⟩,⟨Z2269,Z7691,Z2269,Z2269⟩,(R Z3263 u119 119)⟩,⟨⟨Z557,(R Z6014 u119 119),Z557,Z557⟩,⟨(R u93 Z1533 93),(R Z6893 u104 104),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R Z2457 u16 16),Z3633⟩,⟨⟨(R u20 Z999 20),Z6362,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1827,(R Z7207 u104 104),Z1827,Z1827⟩,Z2681,Z3878⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R (R Z5051 u12 12) u60 60) u76 76) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1229,Z6592,Z1229,Z1229⟩,⟨Z2152,Z7572,Z2152,Z2152⟩,(R Z2993 u124 124)⟩,⟨⟨(R u8 Z354 8),(R (R Z5751 u60 60) u124 124),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1411,(R Z6814 u119 119),Z1411,Z1411⟩,⟨(R u109 Z2319 109),(R Z7728 u119 119),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3320⟩,⟨⟨(R u80 Z708 80),(R Z6070 u104 104),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1591 93),Z6985,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2523 49),Z3684⟩,⟨⟨(R u93 Z1082 93),Z6406,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1853,Z7344,Z1853,Z1853⟩,Z2764,(R (R Z4922 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z5225,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R Z1304 u81 81),(R Z6676 u119 119),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2189,Z7612,Z2189,Z2189⟩,Z3041⟩,⟨⟨(R u1 Z408 1),(R (R Z5857 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1483 29),(R Z6835 u119 119),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2337 45),(R Z7797 u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3452⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z6132,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R Z1734 u33 33),(R Z7087 u104 104),(R Z1734 u33 33),(R Z1734 u33 33)⟩,(R u113 Z2556 113),Z3759⟩,⟨⟨Z1128,Z6444,Z1128,Z1128⟩,⟨Z1924,Z7494,Z1924,Z1924⟩,Z2783,(R (R Z4964 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5003 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1169,Z6488,Z1169,Z1169⟩,⟨(R u39 Z1984 39),(R Z7518 u119 119),(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u64 Z2854 64)⟩,⟨⟨(R u8 Z263 8),Z5535,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1357,Z6739,Z1357,Z1357⟩,⟨Z2237,(R Z7661 u104 104),Z2237,Z2237⟩,Z3201⟩,⟨⟨Z512,Z5988,Z512,Z512⟩,⟨(R u29 Z1505 29),Z6863,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u45 Z2395 45),Z3542⟩,⟨⟨(R (R Z984 u81 81) u84 84),Z6242,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R (R Z1814 u97 97) u103 103),Z7122,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R Z2626 u119 119),Z3843⟩⟩,⟨⟨⟨Z87,(R (R Z5036 u12 12) u76 76),Z87,Z87⟩,⟨(R u20 Z1202 20),Z6546,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u8 Z2050 8),Z7546,(R u8 Z2050 8),(R u8 Z2050 8)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u39 (R u8 Z310 8) 39),(R (R Z5669 u60 60) u124 124),(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨Z1394,Z6799,Z1394,Z1394⟩,⟨(R (R Z2291 u76 76) u124 124),Z7700,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,(R u64 Z3272 64)⟩,⟨⟨(R Z561 u76 76),Z6024,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1556 29),Z6947,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2491 49),Z3642⟩,⟨⟨(R u20 Z1003 20),(R Z6370 u104 104),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1831,Z7308,Z1831,Z1831⟩,(R u113 Z2726 113),(R (R Z4904 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R (R Z5055 u12 12) u60 60) u76 76) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z6608 u104 104),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2165,(R Z7580 u104 104),Z2165,Z2165⟩,(R Z2998 u124 124)⟩,⟨⟨(R u8 Z360 8),(R (R Z5771 u60 60) u124 124),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u20 Z1415 20),Z6820,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2323 109),Z7738,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3337⟩,⟨⟨Z722,Z6082,Z722,Z722⟩,⟨(R u93 Z1595 93),Z7029,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u49 Z2528 49),Z3719⟩,⟨⟨Z1107,Z6414,Z1107,Z1107⟩,⟨Z1860,Z7348,Z1860,Z1860⟩,Z2771,(R (R Z4933 u12 12) u76 76)⟩⟩,⟨⟨⟨Z194,Z5234,Z194,Z194⟩,⟨Z1323,(R Z6692 u119 119),Z1323,Z1323⟩,⟨Z2197,Z7625,Z2197,Z2197⟩,Z3045⟩,⟨⟨Z455,(R (R Z5867 u60 60) u124 124),Z455,Z455⟩,⟨(R u93 Z1487 93),(R Z6840 u104 104),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2357 109),(R Z7806 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3458⟩,⟨⟨Z883,Z6146,Z883,Z883⟩,⟨Z1750,Z7092,Z1750,Z1750⟩,(R u49 Z2576 49),Z3773⟩,⟨⟨Z1135,Z6456,Z1135,Z1135⟩,⟨Z1946,Z7498,Z1946,Z1946⟩,(R u39 Z2797 39),(R (R Z4968 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z5009 u12 12) u60 60) u76 76) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1179,(R Z6502 u104 104),Z1179,Z1179⟩,⟨(R u39 Z2001 39),(R Z7531 u104 104),(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u64 Z2860 64)⟩,⟨⟨Z283,Z5555,Z283,Z283⟩,⟨Z1362,Z6768,Z1362,Z1362⟩,⟨Z2241,Z7667,Z2241,Z2241⟩,(R Z3208 u128 128)⟩,⟨⟨(R Z534 u12 12),Z5996,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1509 29),Z6872,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u109 Z2409 109),Z3575⟩,⟨⟨(R u20 Z991 20),Z6260,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1819,Z7128,Z1819,Z1819⟩,(R Z2649 u60 60),Z3853⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5041 u12 12) u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 (R u8 Z1207 8) 20),(R Z6572 u104 104),(R u20 (R u8 Z1207 8) 20),(R u20 (R u8 Z1207 8) 20)⟩,⟨(R u109 Z2121 109),Z7554,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2946⟩,⟨⟨Z340,(R (R Z5705 u60 60) u124 124),Z340,Z340⟩,⟨Z1401,Z6803,Z1401,Z1401⟩,⟨(R u45 Z2298 45),(R Z7707 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u64 Z3279 64)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6046,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1567 29),Z6965,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2506 113),Z3649⟩,⟨⟨(R u20 Z1007 20),Z6378,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1835,Z7321,Z1835,Z1835⟩,Z2750,(R (R Z4909 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5146,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1253 u72 72) u84 84),(R Z6620 u104 104),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2178,Z7585,Z2178,Z2178⟩,Z3018⟩,⟨⟨(R u8 Z369 8),Z5800,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R (R Z1460 u76 76) u84 84),Z6824,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2328 109),Z7748,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3397⟩,⟨⟨(R u80 Z755 80),Z6106,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u80 Z1640 80),Z7057,(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u49 Z2532 49),Z3729⟩,⟨⟨Z1116,Z6422,Z1116,Z1116⟩,⟨(R Z1867 u104 104),Z7364,(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2775,(R (R Z4952 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5295 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1336,Z6718,Z1336,Z1336⟩,⟨Z2211,Z7637,Z2211,Z2211⟩,(R Z3049 u124 124)⟩,⟨⟨(R Z481 u12 12),Z5954,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u93 Z1491 93),Z6845,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2361 109),(R Z7833 u119 119),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3464⟩,⟨⟨Z928,(R Z6156 u119 119),Z928,Z928⟩,⟨(R Z1761 u97 97),Z7098,(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u49 Z2586 49),Z3810⟩,⟨⟨Z1140,(R Z6464 u104 104),Z1140,Z1140⟩,⟨Z1960,(R Z7504 u104 104),Z1960,Z1960⟩,Z2841,(R (R Z4977 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23395 ok23395)
