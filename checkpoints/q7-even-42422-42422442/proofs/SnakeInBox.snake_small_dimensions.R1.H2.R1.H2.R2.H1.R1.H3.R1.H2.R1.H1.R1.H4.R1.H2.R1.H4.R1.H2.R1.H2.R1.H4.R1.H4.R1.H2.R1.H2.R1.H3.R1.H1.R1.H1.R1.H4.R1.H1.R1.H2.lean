import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s40957 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136904835801273) (lf 57349) (lf 57349)) (node (lf 1315106070263595045) (lf 9150485859658302554128) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 126457260597382) (lf 139651667968076) (lf 126457260597382) (lf 126457260597382)) (node (lf 16980353237) (lf 8559928836122088685576) (lf 16980353237) (lf 16980353237))) (node (node (lf 13490004101) (lf 3178761) (lf 13490004101) (lf 13490004101)) (node (lf 3154468879) (lf 136351522422836) (lf 3154468879) (lf 3154468879)) (node (lf 100344237589254090412032012) (lf 1130531059214909452) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638241477) (lf 9076734911060837531662) (lf 15638241477) (lf 15638241477))) (node (node (lf 711647915559436422) (lf 3293509) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 34638441930775) (lf 7822320292945868685340) (lf 34638441930775) (lf 34638441930775)) (node (lf 16309215443) (lf 1130522263792844822) (lf 16309215443) (lf 16309215443)) (node (lf 1135037413930598604) (lf 9076770969544670511172) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 47832446984199) (lf 3449251) (lf 47832446984199) (lf 47832446984199)) (node (lf 8389107757) (lf 136350985551916) (lf 8389107757) (lf 8389107757)) (node (lf 9076798002144061472918) (lf 1130517868967493702) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 69827109511271))) (node (node (node (lf 2483101701) (lf 16980549853) (lf 2483101701) (lf 2483101701)) (node (lf 1892527) (lf 112160655638556) (lf 1892527) (lf 1892527)) (node (lf 44535120437257) (lf 1130481580922486792) (lf 44535120437257) (lf 44535120437257)) (node (lf 8523603999) (lf 9002947931467330224136) (lf 8523603999) (lf 8523603999))) (node (node (lf 24740957921293) (lf 3162391) (lf 24740957921293) (lf 24740957921293)) (node (lf 167130062766124) (lf 1572928) (lf 167130062766124) (lf 167130062766124)) (node (lf 130305886822541) (lf 1130504671069667342) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040927463) (lf 7674674279463350894614) (lf 16040927463) (lf 16040927463))) (node (node (lf 79724190736521) (lf 3375445) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653869361651925142) (lf 9372080982320913285148) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704738771155) (lf 1130517866685792292) (lf 134704738771155) (lf 134704738771155)) (node (lf 131407344877742) (lf 9003083079038570184784) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 963870385950048390) (lf 85771570872336) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4228309023) (lf 109962840309806) (lf 4228309023) (lf 4228309023)) (node (lf 136903762043093) (lf 1130522267685158992) (lf 136903762043093) (lf 136903762043093)) (lf 136905775440087))) (node (node (node (lf 13221666949) (lf 17114833121) (lf 13221666949) (lf 13221666949)) (node (lf 127555698196616) (lf 138549069316126) (lf 127555698196616) (lf 127555698196616)) (node (lf 119310502125705) (lf 972862740790706184) (lf 119310502125705) (lf 119310502125705)) (node (lf 15101305049) (lf 7969822179145682452492) (lf 15101305049) (lf 15101305049))) (node (node (lf 95117487743109) (lf 3227941) (lf 95117487743109) (lf 95117487743109)) (node (lf 31339638579221) (lf 139651667968076) (lf 31339638579221) (lf 31339638579221)) (node (lf 6375923727) (lf 1107970730014720014) (lf 6375923727) (lf 6375923727)) (node (lf 1621361843598295112) (lf 9076689887159191650340) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 14161191059) (lf 3440993) (lf 14161191059) (lf 14161191059)) (node (lf 136902151184565) (lf 116558836432926) (lf 136902151184565) (lf 136902151184565)) (node (lf 9003002018649834406036) (lf 1130512370469748792) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 68727329415221)) (node (node (lf 12684861581) (lf 6346382602065745772560) (lf 12684861581) (lf 12684861581)) (node (lf 4362592313) (lf 112162266251316) (lf 4362592313) (lf 4362592313)) (node (lf 778323) (lf 1098997066737025112) (lf 778323) (lf 778323)) (lf 2039929))) (node (node (node (lf 13355835527) (lf 3187075) (lf 13355835527) (lf 13355835527)) (node (lf 4094009357) (lf 109962840309806) (lf 4094009357) (lf 4094009357)) (node (lf 8560262142083443769480) (lf 1130484879725854732) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1990887) (lf 7969732108252646506510) (lf 1990887) (lf 1990887))) (node (node (lf 25840603766799) (lf 3309881) (lf 25840603766799) (lf 25840603766799)) (node (lf 103916265447573) (lf 139654889193596) (lf 103916265447573) (lf 103916265447573)) (node (lf 123709085556937) (lf 1062934734143586324) (lf 123709085556937) (lf 123709085556937)) (node (lf 15772246187) (lf 9076734934150581715000) (lf 15772246187) (lf 15772246187))) (node (node (lf 117110136283283) (lf 3195245) (lf 117110136283283) (lf 117110136283283)) (node (lf 2056383) (lf 98967589650476) (lf 2056383) (lf 2056383)) (node (lf 135804653084887) (lf 1130512371275055172) (lf 135804653084887) (lf 135804653084887)) (lf 139104933028021)) (node (node (lf 12953313437) (lf 94567664025616) (lf 12953313437) (lf 12953313437)) (node (lf 125908377247941) (lf 9298077857433082495048) (lf 125908377247941) (lf 125908377247941)) (node (lf 1663131) (lf 1108015261108060268) (lf 1663131) (lf 1663131)) (lf 136905775554777)))) (node (node (node (node (lf 155659) (lf 1007731) (lf 155659) (lf 155659)) (node (lf 11611185285) (lf 9150548910053085855760) (lf 11611185285) (lf 11611185285)) (node (lf 44535120453701) (lf 9372062998708729348180) (lf 44535120453701) (lf 44535120453701)) (node (lf 16980353181) (lf 7969732104954111623176) (lf 16980353181) (lf 16980353181))) (node (node (lf 1006739467) (lf 3293449) (lf 1006739467) (lf 1006739467)) (node (lf 11745452175) (lf 109963377180726) (lf 11745452175) (lf 11745452175)) (node (lf 114912724082829) (lf 1130534357749841932) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676901) (lf 7231862348601457147924) (lf 15906676901) (lf 15906676901))) (node (node (lf 783713206178758790) (lf 3227975) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11437260579666835947542) (lf 7822338307344378200092) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 1744981) (lf 1130533258909286422) (lf 1744981) (lf 1744981)) (node (lf 9298226494919463764140) (lf 9002947965552190685254) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10256777044238822162438) (lf 3391869) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 16980123837) (lf 6715425586424339398702) (lf 16980123837) (lf 16980123837)) (node (lf 66526426882133) (lf 1130531063107223622) (lf 66526426882133) (lf 66526426882133)) (lf 69826975260727))) (node (node (node (lf 4630618117) (lf 139104664527037) (lf 4630618117) (lf 4630618117)) (node (lf 12282355847) (lf 136349911810076) (lf 12282355847) (lf 12282355847)) (node (lf 57730333810761) (lf 1130485978969063432) (lf 57730333810761) (lf 57730333810761)) (node (lf 14967038111) (lf 9002983960264349253640) (lf 14967038111) (lf 14967038111))) (node (node (lf 42334217805837) (lf 3375389) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466419) (lf 112163608428616) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132620) (lf 1130512367651176462) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577847527) (lf 7969930271034297679894) (lf 16577847527) (lf 16577847527))) (node (node (lf 114908697059465) (lf 3424599) (lf 114908697059465) (lf 114908697059465)) (node (lf 66524816023607) (lf 7895981169550786134046) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510599237829) (lf 1130531060825522212) (lf 121510599237829) (lf 121510599237829)) (node (lf 1990771) (lf 9076897081329353392216) (lf 1990771) (lf 1990771))) (node (node (lf 237595) (lf 98965710602256) (lf 237595) (lf 237595)) (node (lf 8523341855) (lf 9150593962542034059310) (lf 8523341855) (lf 8523341855)) (node (lf 123709622493385) (lf 1130533262801600592) (lf 123709622493385) (lf 123709622493385)) (lf 140204310421687))) (node (node (node (lf 1006706695) (lf 17114603713) (lf 1006706695) (lf 1006706695)) (node (lf 11611234443) (lf 100067101294636) (lf 11611234443) (lf 11611234443)) (node (lf 114912455598217) (lf 1130531058946473992) (lf 114912455598217) (lf 114912455598217)) (node (lf 15101272273) (lf 9002947933666353479692) (lf 15101272273) (lf 15101272273))) (node (node (lf 112711552868493) (lf 3244331) (lf 112711552868493) (lf 112711552868493)) (node (lf 64325255864341) (lf 138552693194836) (lf 64325255864341) (lf 64325255864341)) (node (lf 12322920488879407054862) (lf 1130493676355878932) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 136904835899593) (lf 8781587017975575740452) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1220629) (lf 3539297) (lf 1220629) (lf 1220629)) (node (lf 516157) (lf 9371909846634584522782) (lf 516157) (lf 516157)) (node (lf 1761367) (lf 1130522266074546232) (lf 1761367) (lf 1761367)) (lf 68727329300533)) (node (node (lf 8117414155484147122316) (lf 9150287701274697891856) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1581245) (lf 9372080995515052818484) (lf 1581245) (lf 1581245)) (node (lf 1810643) (lf 1062977065811017832) (lf 1810643) (lf 1810643)) (lf 66528440295513))) (node (node (node (lf 1122313) (lf 3260675) (lf 1122313) (lf 1122313)) (node (lf 130303739125925) (lf 1425454) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772262603) (lf 1130493675819008012) (lf 15772262603) (lf 15772262603)) (node (lf 7315726437) (lf 9002749776382260445198) (lf 7315726437) (lf 7315726437))) (node (node (lf 2080497675) (lf 3506491) (lf 2080497675) (lf 2080497675)) (node (lf 134702859460773) (lf 7379472334386467536924) (lf 134702859460773) (lf 134702859460773)) (node (lf 1008921229187940496) (lf 1130537656821645332) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 68726792478765) (lf 9003056044246666379320) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 117110136283269) (lf 3309935) (lf 117110136283269) (lf 117110136283269)) (node (lf 1400987) (lf 9297978762848117375020) (lf 1400987) (lf 1400987)) (node (lf 135804250415255) (lf 1130522266879852612) (lf 135804250415255) (lf 135804250415255)) (lf 139104664461525)) (node (node (lf 15101075615) (lf 95667175669776) (lf 15101075615) (lf 15101075615)) (node (lf 1026932878649892996) (lf 9298122893429356281928) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 6510321741) (lf 1130537662861443182) (lf 6510321741) (lf 6510321741)) (lf 16712130745)))) (node (node (node (node (lf 1204357) (lf 2056435) (lf 1204357) (lf 1204357)) (node (lf 15369281669) (lf 139647641436176) (lf 15369281669) (lf 15369281669)) (node (lf 48933703852103) (lf 85221547401228) (lf 48933703852103) (lf 48933703852103)) (node (lf 794719) (lf 7674728314962298044424) (lf 794719) (lf 794719))) (node (node (lf 13624254603) (lf 3244301) (lf 13624254603) (lf 13624254603)) (node (lf 16040583343) (lf 1490998) (lf 16040583343) (lf 16040583343)) (node (lf 121510062301381) (lf 1130538755796418572) (lf 121510062301381) (lf 121510062301381)) (node (lf 9003074085041038983332) (lf 7674728321559367811092) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 44531361898509) (lf 3391821) (lf 44531361898509) (lf 44531361898509)) (node (lf 16577405111) (lf 9150539909450900865052) (lf 16577405111) (lf 16577405111)) (node (lf 64327403610181) (lf 1130504672546062372) (lf 64327403610181) (lf 64327403610181)) (node (lf 8523735143) (lf 8560262142076933308496) (lf 8523735143) (lf 8523735143))) (node (node (lf 118209782145171) (lf 3539325) (lf 118209782145171) (lf 118209782145171)) (node (lf 12684992669) (lf 9297969756748374245422) (lf 12684992669) (lf 12684992669)) (node (lf 66526963769429) (lf 1130534361642156102) (lf 66526963769429) (lf 66526963769429)) (lf 113039213253971786519461942))) (node (node (node (lf 9463472261) (lf 14093884496544902398014) (lf 9463472261) (lf 9463472261)) (node (lf 1351817) (lf 95668115193886) (lf 1351817) (lf 1351817)) (node (lf 114912455614661) (lf 1130504670667014152) (lf 114912455614661) (lf 114912455614661)) (node (lf 53332555800657) (lf 7969633027961332547596) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 81000834017453136398098436) (lf 3522845) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 12282405043) (lf 136352864600136) (lf 12282405043) (lf 12282405043)) (node (lf 7449747527) (lf 1130522263255973902) (lf 7449747527) (lf 7449747527)) (node (lf 2023655) (lf 8560118002699601379364) (lf 2023655) (lf 2023655))) (node (node (lf 14026940557) (lf 3342681) (lf 14026940557) (lf 14026940557)) (node (lf 1405189058732695606) (lf 7822203200455068467230) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 119311307415701) (lf 1130534359360454692) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443662547) (lf 9076897092324469669996) (lf 16443662547) (lf 16443662547))) (node (node (lf 1269907) (lf 112159850332176) (lf 1269907) (lf 1269907)) (node (lf 17114341567) (lf 7527091336166825705524) (lf 17114341567) (lf 17114341567)) (node (lf 1008925627905638600) (lf 1130537660848177232) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 140204310192311))) (node (node (node (lf 4764852231) (lf 16711950529) (lf 4764852231) (lf 4764852231)) (node (lf 1053937981860438154) (lf 116559775957036) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 128107668971721) (lf 1130534357481406472) (lf 128107668971721) (lf 128107668971721)) (node (lf 876645) (lf 9076861010750892507148) (lf 876645) (lf 876645))) (node (node (lf 112711552966797) (lf 3309873) (lf 112711552966797) (lf 112711552966797)) (node (lf 93091568025198314593337364) (lf 138552827412566) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510223437) (lf 891797948303196180) (lf 6510223437) (lf 6510223437)) (node (lf 1117020816129425608) (lf 8707836070477622345764) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 29139004465157) (lf 3309923) (lf 29139004465157) (lf 29139004465157)) (node (lf 1564861) (lf 6641611587432091074604) (lf 1564861) (lf 1564861)) (node (lf 65426915254295) (lf 1130533261190987832) (lf 65426915254295) (lf 65426915254295)) (lf 139104933028083)) (node (node (lf 10551960982613777399822) (lf 7822131135164449013776) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11953868503918762827780) (lf 109964048269376) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1827027) (lf 1099005862830047336) (lf 1827027) (lf 1827027)) (lf 66528306077753))) (node (node (node (lf 1188989884648439812) (lf 3326211) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 130304812884109) (lf 100067638165556) (lf 130304812884109) (lf 130304812884109)) (node (lf 1679437) (lf 1130511268005314572) (lf 1679437) (lf 1679437)) (node (lf 7852630117) (lf 7969822180245194080270) (lf 7852630117) (lf 7852630117))) (node (node (lf 87420906365067) (lf 3440961) (lf 87420906365067) (lf 87420906365067)) (node (lf 9002857885867424759972) (lf 95667980976156) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1008921229187940496) (lf 1130493676490096662) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 13429720636300764741676) (lf 7674737355146901635140) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 954862087049461892) (lf 3277173) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362575925) (lf 109962706092076) (lf 4362575925) (lf 4362575925)) (node (lf 135804653068487) (lf 1130533261996294212) (lf 135804653068487) (lf 135804653068487)) (lf 9298276040563618513108)) (node (node (lf 15101075601) (lf 100065222246416) (lf 15101075601) (lf 15101075601)) (node (lf 5839069255) (lf 9298276015816687157320) (lf 5839069255) (lf 5839069255)) (node (lf 8389369941) (lf 1130538762775740532) (lf 8389369941) (lf 8389369941)) (lf 16712114393)))) (node (node (node (node (lf 80273610948740) (lf 14020088513050675216444) (lf 80273610948740) (lf 80273610948740)) (node (lf 125906229436549) (lf 95667980976156) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933166964745) (lf 130852286586990) (lf 48933166964745) (lf 48933166964745)) (node (lf 8523604055) (lf 7969885227341442498568) (lf 8523604055) (lf 8523604055))) (node (node (lf 1155085) (lf 3457297) (lf 1155085) (lf 1155085)) (node (lf 3154485265) (lf 109964048269376) (lf 3154485265) (lf 3154485265)) (node (lf 121510062301325) (lf 1130485979371716622) (lf 121510062301325) (lf 121510062301325)) (node (lf 7047274567) (lf 7674584207470803320854) (lf 7047274567) (lf 7047274567))) (node (node (lf 1140957193) (lf 3244369) (lf 1140957193) (lf 1140957193)) (node (lf 135801968418967) (lf 138548935098396) (lf 135801968418967) (lf 135801968418967)) (node (lf 64327135043605) (lf 1130512369127571492) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203773485231) (lf 9076770976141740277840) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 118209782145159) (lf 3441023) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362592311) (lf 7822284274044454305838) (lf 4362592311) (lf 4362592311)) (node (lf 12691900407449987498056) (lf 1130538759688732742) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 136905775538359))) (node (node (node (lf 10000375941) (lf 17114783935) (lf 10000375941) (lf 10000375941)) (node (lf 1908873) (lf 112160789856286) (lf 1908873) (lf 1908873)) (node (lf 119311039013063) (lf 1130512367248523272) (lf 119311039013063) (lf 119311039013063)) (node (lf 1585320401457348688) (lf 7674584201973245181964) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 95118293049483) (lf 3473695) (lf 95118293049483) (lf 95118293049483)) (node (lf 16308953267) (lf 117661435084876) (lf 16308953267) (lf 16308953267)) (node (lf 7449698375) (lf 1071941932995690510) (lf 7449698375) (lf 7449698375)) (node (lf 1621361843598311524) (lf 7674737337554715590692) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 1543675923) (lf 3490139) (lf 1543675923) (lf 1543675923)) (node (lf 12953526455) (lf 7822239229252087496734) (lf 12953526455) (lf 12953526455)) (node (lf 134705007206549) (lf 1130538757407031332) (lf 134705007206549) (lf 134705007206549)) (lf 16309182643)) (node (node (lf 10478164998020038606868) (lf 1179664) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12819226783) (lf 109963242962996) (lf 12819226783) (lf 12819226783)) (node (lf 1117015867454554312) (lf 1130531064315183192) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 9372063017957968232630))) (node (node (node (lf 1122439) (lf 139654889996480) (lf 1122439) (lf 1122439)) (node (lf 24741897609229) (lf 138550008840236) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262142083443769540) (lf 1130538755527983112) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1892581) (lf 6789140487533087719438) (lf 1892581) (lf 1892581))) (node (node (lf 7527046286980976582794) (lf 3424567) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 99517816152213) (lf 2064508) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750395977) (lf 972862741596012564) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906726091) (lf 7674728341350577111096) (lf 15906726091) (lf 15906726091))) (node (node (lf 10182981059645083369476) (lf 3228009) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 2056381) (lf 7379508371979579588652) (lf 2056381) (lf 2056381)) (node (lf 119311441748167) (lf 1130537659237564472) (lf 119311441748167) (lf 119311441748167)) (lf 139104664576181)) (node (node (lf 12819095695) (lf 6641602564839673528336) (lf 12819095695) (lf 12819095695)) (node (lf 117111747322053) (lf 136352327729216) (lf 117111747322053) (lf 117111747322053)) (node (lf 1728715) (lf 1071986464089030764) (lf 1728715) (lf 1728715)) (lf 13872496543863466033208))) (node (node (node (lf 110510650499207) (lf 3482023) (lf 110510650499207) (lf 110510650499207)) (node (lf 1062952877763674252) (lf 116560312827956) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 59928820162573) (lf 1130517865075179532) (lf 59928820162573) (lf 59928820162573)) (node (lf 7852564517) (lf 7674737325460087685134) (lf 7852564517) (lf 7852564517))) (node (node (lf 96217938927759) (lf 3178821) (lf 96217938927759) (lf 96217938927759)) (node (lf 9002857885867424645268) (lf 9150404801462079504412) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12470512451469814947858) (lf 891797948437413910) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 139104127590605) (lf 8560226106682844512324) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 30238650327059) (lf 3252619) (lf 30238650327059) (lf 30238650327059)) (node (lf 4094074925) (lf 9150503889449974857772) (lf 4094074925) (lf 4094074925)) (node (lf 9076798002144061571270) (lf 1130537660042870852) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9298262528114529304756)) (node (node (lf 123158188507280) (lf 9371810759746200797200) (lf 123158188507280) (lf 123158188507280)) (node (lf 127008023060679) (lf 9298113888429124780108) (lf 127008023060679) (lf 127008023060679)) (node (lf 8389369885) (lf 7969624018563054534664) (lf 8389369885) (lf 8389369885)) (lf 136905641107641))))) (node (node (node (node (node (lf 155653) (lf 9187586568371679461560) (lf 155653) (lf 155653)) (node (lf 1315106069726666756) (lf 112159850332176) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 1035945575462789254) (lf 136353669906516) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 14832803997) (lf 7674512142180183867400) (lf 14832803997) (lf 14832803997))) (node (node (lf 13490069641) (lf 3211529) (lf 13490069641) (lf 13490069641)) (node (lf 4228243471) (lf 138550545711156) (lf 4228243471) (lf 4228243471)) (node (lf 100344827939109294114947084) (lf 1062934733606715404) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638241445) (lf 8707836058382994440206) (lf 15638241445) (lf 15638241445))) (node (node (lf 783705509597364358) (lf 3342661) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 65425170178103) (lf 109961632350236) (lf 65425170178103) (lf 65425170178103)) (node (lf 14430134419) (lf 1044920335768289302) (lf 14430134419) (lf 14430134419)) (node (lf 1135037413930598572) (lf 9076861041537218084932) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10256632915856606773254) (lf 3187075) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8389107741) (lf 139649520484396) (lf 8389107741) (lf 8389107741)) (node (lf 9076798001593970114710) (lf 972886381565771846) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 69827109511255))) (node (node (node (lf 4630585349) (lf 16980549821) (lf 4630585349) (lf 4630585349)) (node (lf 1499271) (lf 116558702215196) (lf 1499271) (lf 1499271)) (node (lf 57730333745221) (lf 698139315229851656) (lf 57730333745221) (lf 57730333745221)) (node (lf 15101321431) (lf 9076734907762302648328) (lf 15101321431) (lf 15101321431))) (node (node (lf 42333143965709) (lf 3211543) (lf 42333143965709) (lf 42333143965709)) (node (lf 167128854790160) (lf 136352327729216) (lf 167128854790160) (lf 167128854790160)) (node (lf 8707854109071898132676) (lf 882790748645785614) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577798375) (lf 7674728322658879438870) (lf 16577798375) (lf 16577798375))) (node (node (lf 9731956877) (lf 3391829) (lf 9731956877) (lf 9731956877)) (node (lf 1515577) (lf 6641602572536254922782) (lf 1515577) (lf 1515577)) (node (lf 119311307530389) (lf 972867689868099620) (lf 119311307530389) (lf 119311307530389)) (node (lf 139654017663150) (lf 9003056061838852423768) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 963870386419851398) (lf 86871082516496) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8523341879) (lf 9150503890549486485550) (lf 8523341879) (lf 8523341879)) (node (lf 123709622509769) (lf 1044949473161969744) (lf 123709622509769) (lf 123709622509769)) (lf 136905775440055))) (node (node (node (lf 13221798021) (lf 17114833089) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 139648580960286) (lf 1400875) (lf 1400875)) (node (lf 128106595147913) (lf 972852294557827080) (lf 128106595147913) (lf 128106595147913)) (node (lf 15101305041) (lf 7674728317161321299980) (lf 15101305041) (lf 15101305041))) (node (node (lf 112709673787525) (lf 3260709) (lf 112709673787525) (lf 112709673787525)) (node (lf 64325255864371) (lf 117661971955796) (lf 64325255864371) (lf 64325255864371)) (node (lf 7449665551) (lf 1130538755930636302) (lf 7449665551) (lf 7449665551)) (node (lf 136904835915977) (lf 7969930278730879074340) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 12013723795) (lf 3473761) (lf 12013723795) (lf 12013723795)) (node (lf 16711622837) (lf 9150539910550412492830) (lf 16711622837) (lf 16711622837)) (node (lf 9002984002601856041108) (lf 936849887965347896) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 68727597867093)) (node (node (lf 14832345229) (lf 6715317483540607893520) (lf 14832345229) (lf 14832345229)) (node (lf 1441187619047702584) (lf 9298077846437966217268) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 778315) (lf 1130537661385048152) (lf 778315) (lf 778315)) (lf 66528440393833))) (node (node (node (lf 1237127) (lf 3195139) (lf 1237127) (lf 1237127)) (node (lf 7315234829) (lf 112161863598126) (lf 7315234829) (lf 7315234829)) (node (lf 8560262142083443753096) (lf 698140415009931276) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1990891) (lf 8560027918612425900046) (lf 1990891) (lf 1990891))) (node (node (lf 2080514063) (lf 3326265) (lf 2080514063) (lf 2080514063)) (node (lf 101716973625493) (lf 7822131141761518780444) (lf 101716973625493) (lf 101716973625493)) (node (lf 114912724066449) (lf 1130533258775068692) (lf 114912724066449) (lf 114912724066449)) (node (lf 9224444023324234301610) (lf 8560262128882793775160) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 99516339626117) (lf 3244397) (lf 99516339626117) (lf 99516339626117)) (node (lf 1466539) (lf 9297969755648862617644) (lf 1466539) (lf 1466539)) (node (lf 122610110881943) (lf 936856485035114564) (lf 122610110881943) (lf 122610110881943)) (lf 136905641205973)) (node (node (lf 15100797085) (lf 9297933711458680799248) (lf 15100797085) (lf 15100797085)) (node (lf 117111747289221) (lf 116561655005256) (lf 117111747289221) (lf 117111747289221)) (node (lf 9224371956932425629850) (lf 1108015258960576620) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 136905775554745)))) (node (node (node (node (lf 1161938600137375748) (lf 1007723) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 15369347237) (lf 123154966773776) (lf 15369347237) (lf 15369347237)) (node (lf 48933166964805) (lf 9372081013107238862932) (lf 48933166964805) (lf 48933166964805)) (node (lf 9298167940976408625308) (lf 7674674271766769500168) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 2885804043) (lf 3326217) (lf 2885804043) (lf 2885804043)) (node (lf 16040452267) (lf 112162400469046) (lf 16040452267) (lf 16040452267)) (node (lf 130305886871749) (lf 1098963530625744908) (lf 130305886871749) (lf 130305886871749)) (node (lf 16443547845) (lf 7305649324896429572116) (lf 16443547845) (lf 16443547845))) (node (node (lf 1187857) (lf 3260743) (lf 1187857) (lf 1187857)) (node (lf 11437512784544570728498) (lf 9298077833243826683932) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 48933972369477) (lf 1071941933532561430) (lf 48933972369477) (lf 48933972369477)) (node (lf 1135037413527748780) (lf 8560262136579375169606) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10256777044239291965446) (lf 3416479) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12685058221) (lf 7084360467899201519662) (lf 12685058221) (lf 12685058221)) (node (lf 53332287348809) (lf 1062958374113345606) (lf 53332287348809) (lf 53332287348809)) (lf 69826975162423))) (node (node (node (lf 2483200005) (lf 9335178535360133824700) (lf 2483200005) (lf 2483200005)) (node (lf 15503646895) (lf 138548935098396) (lf 15503646895) (lf 15503646895)) (node (lf 48933703852041) (lf 738675560167014408) (lf 48933703852041) (lf 48933703852041)) (node (lf 17114587295) (lf 9076861008551869251592) (lf 17114587295) (lf 17114587295))) (node (node (lf 80999653353768227677749252) (lf 3391773) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3691421747) (lf 116561655005256) (lf 3691421747) (lf 3691421747)) (node (lf 8707854107422429315212) (lf 936833944174329870) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911047) (lf 9076861016248450646038) (lf 16040911047) (lf 16040911047))) (node (node (lf 14026940559) (lf 3211609) (lf 14026940559) (lf 14026940559)) (node (lf 66524816023605) (lf 94568603549726) (lf 66524816023605) (lf 66524816023605)) (node (lf 134705007239381) (lf 1062939682415673380) (lf 134705007239381) (lf 134705007239381)) (node (lf 7986913395) (lf 9076861061328427384936) (lf 7986913395) (lf 7986913395))) (node (node (lf 253979) (lf 100065222246416) (lf 253979) (lf 253979)) (node (lf 12953575607) (lf 136351119769646) (lf 12953575607) (lf 12953575607)) (node (lf 136904298930389) (lf 1071971070926241872) (lf 136904298930389) (lf 136904298930389)) (lf 135805995245751))) (node (node (node (lf 1543577607) (lf 16980582625) (lf 1543577607) (lf 1543577607)) (node (lf 15772000427) (lf 105564659515436) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906181) (lf 1062934733338279944) (lf 128107668906181) (lf 128107668906181)) (node (lf 1843417) (lf 9076734909961325903884) (lf 1843417) (lf 1843417))) (node (node (lf 95118293049477) (lf 3211569) (lf 95118293049477) (lf 95118293049477)) (node (lf 64324987297813) (lf 139652204838996) (lf 64324987297813) (lf 64324987297813)) (node (lf 12322920488879407022094) (lf 1130504671472320532) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 16712016101) (lf 9002947946860493013028) (lf 16712016101) (lf 16712016101))) (node (node (lf 29139004465171) (lf 3162467) (lf 29139004465171) (lf 29139004465171)) (node (lf 516147) (lf 136350046027806) (lf 516147) (lf 516147)) (node (lf 48934106587207) (lf 1044936279022436408) (lf 48934106587207) (lf 48934106587207)) (lf 68727329169461)) (node (node (lf 1302559) (lf 9371648630159615164432) (lf 1302559) (lf 1302559)) (node (lf 1581241) (lf 109963377180726) (lf 1581241) (lf 1581241)) (node (lf 1810635) (lf 1130533264412213352) (lf 1810635) (lf 1810635)) (lf 66528440295481))) (node (node (node (lf 1188959098322862084) (lf 3285391) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 130303739125901) (lf 136351119769646) (lf 130303739125901) (lf 130303739125901)) (node (lf 13758980235) (lf 828747552983023628) (lf 13758980235) (lf 13758980235)) (node (lf 7852597349) (lf 9076536752677232869390) (lf 7852597349) (lf 7852597349))) (node (node (lf 2080497671) (lf 3350935) (lf 2080497671) (lf 2080497671)) (node (lf 134702859460757) (lf 7527046286976412385308) (lf 134702859460757) (lf 134702859460757)) (node (lf 114912656949392) (lf 1107970730417373204) (lf 114912656949392) (lf 114912656949392)) (node (lf 68726792429645) (lf 9076843020541638803512) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 810733704834072708) (lf 3342703) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 2056363) (lf 9371765739143089799212) (lf 2056363) (lf 2056363)) (node (lf 135804116164807) (lf 1044942876092203076) (lf 135804116164807) (lf 135804116164807)) (lf 139104664461493)) (node (node (lf 12953297041) (lf 9297942718657935556624) (lf 12953297041) (lf 12953297041)) (node (lf 1026937276696404100) (lf 9371909869724328706120) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 8389402717) (lf 1108016360619688046) (lf 8389402717) (lf 8389402717)) (lf 136905775456473)))) (node (node (node (node (lf 1138823) (lf 2056427) (lf 1138823) (lf 1138823)) (node (lf 99517413499013) (lf 9298275985030361579536) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874311) (lf 85221681618958) (lf 57729796874311) (lf 57729796874311)) (node (lf 8523620447) (lf 7969876220142187741192) (lf 8523620447) (lf 8523620447))) (node (node (lf 11476787339) (lf 3162383) (lf 11476787339) (lf 11476787339)) (node (lf 16040452239) (lf 136351656640566) (lf 16040452239) (lf 16040452239)) (node (lf 130306155323589) (lf 698139315632504846) (lf 130306155323589) (lf 130306155323589)) (node (lf 1892455) (lf 7969930269934786052116) (lf 1892455) (lf 1892455))) (node (node (lf 1140973577) (lf 3457357) (lf 1140973577) (lf 1140973577)) (node (lf 135802102669463) (lf 9298113862040845713436) (lf 135802102669463) (lf 135802102669463)) (node (lf 48933972254741) (lf 882795697320525860) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826438291503) (lf 8707836094666878156880) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 100615985488007) (lf 3359103) (lf 100615985488007) (lf 100615985488007)) (node (lf 16980091053) (lf 7379517380278345973806) (lf 16980091053) (lf 16980091053)) (node (lf 66526963769417) (lf 1098987171132375110) (lf 66526963769417) (lf 66526963769417)) (lf 113038991888536552793096246))) (node (node (node (lf 10000343173) (lf 14093884496544365527102) (lf 10000343173) (lf 10000343173)) (node (lf 1908901) (lf 100066161770526) (lf 1908901) (lf 1908901)) (node (lf 119310502125765) (lf 882790748243132424) (lf 119310502125765) (lf 119310502125765)) (node (lf 12986944728738600517712) (lf 7674512144379207122956) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 86321394720907) (lf 3359007) (lf 86321394720907) (lf 86321394720907)) (node (lf 12148170899) (lf 138551887888456) (lf 12148170899) (lf 12148170899)) (node (lf 5436399631) (lf 1044920335231418382) (lf 5436399631) (lf 5436399631)) (node (lf 1892551) (lf 7305793448880598712356) (lf 1892551) (lf 1892551))) (node (node (lf 14026940553) (lf 3359067) (lf 14026940553) (lf 14026940553)) (node (lf 106115288719541) (lf 95668115193886) (lf 106115288719541) (lf 106115288719541)) (node (lf 134704738771093) (lf 1098968479434702884) (lf 134704738771093) (lf 134704738771093)) (lf 16443662515)) (node (node (lf 1269899) (lf 116557896908816) (lf 1269899) (lf 1269899)) (node (lf 12819292335) (lf 7527136372163099492404) (lf 12819292335) (lf 12819292335)) (node (lf 1117015867454570708) (lf 1107999867945271376) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 135805189939383))) (node (node (node (lf 4764917767) (lf 139654890193120) (lf 4764917767) (lf 4764917767)) (node (lf 1417261) (lf 117659287601196) (lf 1417261) (lf 1417261)) (node (lf 119311039013001) (lf 1098963530357309448) (lf 119311039013001) (lf 119311039013001)) (node (lf 942181) (lf 6051198666989325418510) (lf 942181) (lf 942181))) (node (node (lf 6346382602072256233604) (lf 3195187) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 93091568025198314593222676) (lf 139652339056726) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5436448785) (lf 1130512368053829652) (lf 5436448785) (lf 5436448785)) (node (lf 1925227) (lf 9076770951952484466724) (lf 1925227) (lf 1925227))) (node (node (lf 46732801187861) (lf 3342691) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548467) (lf 7527055302971760164908) (lf 1548467) (lf 1548467)) (node (lf 65426781003799) (lf 1071957876786708536) (lf 65426781003799) (lf 65426781003799)) (lf 136905641320661)) (node (node (lf 10671546511) (lf 86871082516496) (lf 10671546511) (lf 10671546511)) (node (lf 11953940561512800755716) (lf 112163071557696) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1827019) (lf 1130537662458789992) (lf 1827019) (lf 1827019)) (lf 66528305946681))) (node (node (node (lf 1188989885118226438) (lf 3350935) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 846771849111306380) (lf 105565196386356) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928551710733) (lf 891797947766325260) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315693637) (lf 7674728318260832927758) (lf 7315693637) (lf 7315693637))) (node (node (lf 96216999387275) (lf 3506497) (lf 96216999387275) (lf 96216999387275)) (node (lf 9002857885867424759956) (lf 7379508363183486566428) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728595) (lf 1130504671606538262) (lf 1728595) (lf 1728595)) (node (lf 139104127639757) (lf 7969885260326791331908) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7822230220957683957892) (lf 3309941) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362575917) (lf 9371846803936382615596) (lf 4362575917) (lf 4362575917)) (node (lf 122609976533143) (lf 1071964473856475204) (lf 122609976533143) (lf 122609976533143)) (lf 9298276040563618513076)) (node (node (lf 105563720745104) (lf 9297978747454954586128) (lf 105563720745104) (lf 105563720745104)) (node (lf 6912925767) (lf 9372062992111659581512) (lf 6912925767) (lf 6912925767)) (node (lf 6241820701) (lf 5239505895649074839560) (lf 6241820701) (lf 6241820701)) (lf 16712114361)))) (node (node (node (node (lf 1089541) (lf 14020088513050138345532) (lf 1089541) (lf 1089541)) (node (lf 1026919682631049348) (lf 100066027552796) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 57729259986953) (lf 698134917183275016) (lf 57729259986953) (lf 57729259986953)) (node (lf 6376054815) (lf 8560181037701221892104) (lf 6376054815) (lf 6376054815))) (node (node (lf 24740957888523) (lf 3522833) (lf 24740957888523) (lf 24740957888523)) (node (lf 4362461201) (lf 112163071557696) (lf 4362461201) (lf 4362461201)) (node (lf 130306155323533) (lf 738675560569667598) (lf 130306155323533) (lf 130306155323533)) (node (lf 7986864231) (lf 7969732112650693017622) (lf 7986864231) (lf 7986864231))) (node (node (lf 5435957261) (lf 3293521) (lf 5435957261) (lf 5435957261)) (node (lf 12819292311) (lf 139648446742556) (lf 12819292311) (lf 12819292311)) (node (lf 102762974726248130400632852) (lf 936838887815544859) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140203773452463) (lf 9003056057440805912656) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 819742003734659206) (lf 3473791) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362592303) (lf 9150449847353957941294) (lf 4362592303) (lf 4362592303)) (node (lf 12691900407449987481672) (lf 972891874627551259) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 140204444672231))) (node (node (node (lf 11074117765) (lf 17114718431) (lf 11074117765) (lf 11074117765)) (node (lf 12416491657) (lf 116558836432926) (lf 12416491657) (lf 12416491657)) (node (lf 128107132035271) (lf 936833943771676680) (lf 128107132035271) (lf 128107132035271)) (node (lf 1585320401457315920) (lf 7969732107153134878732) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 112710479093899) (lf 3490079) (lf 112710479093899) (lf 112710479093899)) (node (lf 16308920467) (lf 1671244) (lf 16308920467) (lf 16308920467)) (node (lf 5033746447) (lf 1130534357884059662) (lf 5033746447) (lf 5033746447)) (node (lf 1621353597059760200) (lf 7969885242734605287460) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 5570207763) (lf 3318163) (lf 5570207763) (lf 5570207763)) (node (lf 136902151184567) (lf 100066161770526) (lf 136902151184567) (lf 136902151184567)) (node (lf 134704470204565) (lf 882806692436803640) (lf 134704470204565) (lf 134704470204565)) (lf 9224480056519836713138)) (node (node (lf 10478164998020038606860) (lf 136349106503696) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 17114325167) (lf 9150485879449511854132) (lf 17114325167) (lf 17114325167)) (node (lf 778333) (lf 1062968269717995608) (lf 778333) (lf 778333)) (lf 9150697582724241866934))) (node (node (node (lf 13355786375) (lf 139654621561024) (lf 13355786375) (lf 13355786375)) (node (lf 59926403964941) (lf 139649520484396) (lf 59926403964941) (lf 59926403964941)) (node (lf 7969930299079227113608) (lf 698136016963354636) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1925349) (lf 7231862345302922264590) (lf 1925349) (lf 1925349))) (node (node (lf 7527046286980775231620) (lf 3178809) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134702322573477) (lf 2080894) (lf 134702322573477) (lf 134702322573477)) (node (lf 53331750395921) (lf 1130522263658627092) (lf 53331750395921) (lf 53331750395921)) (node (lf 15906726059) (lf 7969930289725995352120) (lf 15906726059) (lf 15906726059))) (node (node (lf 10182981059645553156100) (lf 3260777) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1564851) (lf 7527082324569524437036) (lf 1564851) (lf 1564851)) (node (lf 135804250415315) (lf 1107986673805738040) (lf 135804250415315) (lf 135804250415315)) (lf 134706483601589)) (node (node (lf 14966579343) (lf 7379472327789397770256) (lf 14966579343) (lf 14966579343)) (node (lf 112713432342661) (lf 9372062987713613070400) (lf 112713432342661) (lf 112713432342661)) (node (lf 2056403) (lf 1099008061853302892) (lf 2056403) (lf 2056403)) (lf 13872496543862660726840))) (node (node (node (lf 13490004103) (lf 3514795) (lf 13490004103) (lf 13490004103)) (node (lf 8707709974640019669132) (lf 117659824472116) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59929625468997) (lf 972862741059141644) (lf 59929625468997) (lf 59929625468997)) (node (lf 6778560549) (lf 7969930266636251168782) (lf 6778560549) (lf 6778560549))) (node (node (lf 96217938911371) (lf 3195205) (lf 96217938911371) (lf 96217938911371)) (node (lf 1499191) (lf 9297978754052024352796) (lf 1499191) (lf 1499191)) (node (lf 14430150867) (lf 1130512368188047382) (lf 14430150867) (lf 14430150867)) (node (lf 139104127590573) (lf 9002947964452679057476) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 47830836371475) (lf 3309943) (lf 47830836371475) (lf 47830836371475)) (node (lf 4094074909) (lf 9298077842039919706156) (lf 4094074909) (lf 4094074909)) (node (lf 8191327264458147414166) (lf 1107993270875504708) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 9298276040562678857908)) (node (node (lf 123158188490896) (lf 7527172381168909221904) (lf 123158188490896) (lf 123158188490896)) (node (lf 118210990497927) (lf 123158993305676) (lf 118210990497927) (lf 118210990497927)) (node (lf 15101305045) (lf 6789041405042750504968) (lf 15101305045) (lf 15101305045)) (lf 16712016089))))) (node (node (node (node (node (lf 90119) (lf 1024123) (lf 90119) (lf 90119)) (node (lf 1315106070263537668) (lf 9150539902853831098384) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 126458200121478) (lf 138552693194836) (lf 126458200121478) (lf 126458200121478)) (node (lf 16980353229) (lf 7969669054559328321544) (lf 16980353229) (lf 16980353229))) (node (node (lf 900799099506311300) (lf 3227913) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449468943) (lf 139650057355316) (lf 7449468943) (lf 7449468943)) (node (lf 114912724082885) (lf 1130533258238197772) (lf 114912724082885) (lf 114912724082885)) (node (lf 16443613413) (lf 9076861011850404134926) (lf 16443613413) (lf 16443613413))) (node (node (lf 783713206245908618) (lf 3162439) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 65424767508503) (lf 9150485866255372320796) (lf 65424767508503) (lf 65424767508503)) (node (lf 16309182611) (lf 1130531059885998102) (lf 16309182611) (lf 16309182611)) (node (lf 1067481769849749676) (lf 7969930297422576746566) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10256777031044682629126) (lf 3219847) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953559221) (lf 9298276000423524368428) (lf 12953559221) (lf 12953559221)) (node (lf 1777753) (lf 1130522267014070342) (lf 1777753) (lf 1777753)) (lf 69827109511223))) (node (node (node (lf 1409392645) (lf 16980484317) (lf 1409392645) (lf 1409392645)) (node (lf 1892535) (lf 117658213859356) (lf 1892535) (lf 1892535)) (node (lf 48933166948361) (lf 1130484879457419272) (lf 48933166948361) (lf 48933166948361)) (node (lf 17114603743) (lf 8560262102494514708488) (lf 17114603743) (lf 17114603743))) (node (node (lf 42334217707533) (lf 3277079) (lf 42334217707533) (lf 42334217707533)) (node (lf 167130062766096) (lf 138551351017536) (lf 167130062766096) (lf 167130062766096)) (node (lf 8117504253868195217548) (lf 1130511268139532302) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15638257863) (lf 7969876227838769135638) (lf 15638257863) (lf 15638257863))) (node (node (lf 114908697059469) (lf 3539285) (lf 114908697059469) (lf 114908697059469)) (node (lf 35737953558581) (lf 7527046288075924013086) (lf 35737953558581) (lf 35737953558581)) (node (lf 134704470319301) (lf 1130522264732368932) (lf 134704470319301) (lf 134704470319301)) (node (lf 139654017630382) (lf 9076843038133824847960) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 7896026205551422750854) (lf 94567664025616) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228243487) (lf 116559910174766) (lf 4228243487) (lf 4228243487)) (node (lf 136904298930391) (lf 1130531063778312272) (lf 136904298930391) (lf 136904298930391)) (lf 136905775308983))) (node (node (node (lf 7231862348606289805445) (lf 17114800353) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10994736874783114616842) (lf 95669054717996) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 119311039013061) (lf 1130522262853320712) (lf 119311039013061) (lf 119311039013061)) (node (lf 1843421) (lf 7969930265536739541004) (lf 1843421) (lf 1843421))) (node (node (lf 95118293082253) (lf 3309861) (lf 95118293082253) (lf 95118293082253)) (node (lf 31339638464533) (lf 1736788) (lf 31339638464533) (lf 31339638464533)) (node (lf 12322920488879407054918) (lf 1130485979774369812) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16712016103) (lf 8560226089090658467876) (lf 16712016103) (lf 16712016103))) (node (node (lf 14161207443) (lf 3490145) (lf 14161207443) (lf 14161207443)) (node (lf 16711688377) (lf 9298113863140357341214) (lf 16711688377) (lf 16711688377)) (node (lf 9003002017000365523092) (lf 1130517868027969592) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 68727597867061)) (node (node (lf 103914386137229) (lf 7379400270195359711248) (lf 103914386137229) (lf 103914386137229)) (node (lf 1581247) (lf 138550545711156) (lf 1581247) (lf 1581247)) (node (lf 104576584825608356753915930) (lf 1108004265991782488) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 66528440393817))) (node (node (node (lf 13355901063) (lf 3219847) (lf 13355901063) (lf 13355901063)) (node (lf 59926403915789) (lf 116559910174766) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663051) (lf 1130485979237498892) (lf 1663051) (lf 1663051)) (node (lf 133056612319460) (lf 8707601871202370748430) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 3154255887) (lf 3359035) (lf 3154255887) (lf 3154255887)) (node (lf 134702591025301) (lf 86871887822876) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709085556881) (lf 1071941933398343700) (lf 123709085556881) (lf 123709085556881)) (node (lf 1941613) (lf 9002983986652628320312) (lf 1941613) (lf 1941613))) (node (node (lf 117108525670533) (lf 3309933) (lf 117108525670533) (lf 117108525670533)) (node (lf 1466523) (lf 9371756731943835041836) (lf 1466523) (lf 1466523)) (node (lf 135804250415303) (lf 1130517868833275972) (lf 135804250415303) (lf 135804250415303)) (lf 136905641205941)) (node (node (lf 12953313425) (lf 9371720687753653223440) (lf 12953313425) (lf 12953313425)) (node (lf 1026937276964864197) (lf 9298113886230101524552) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1810525) (lf 1130538762238869612) (lf 1810525) (lf 1810525)) (lf 16712130793)))) (node (node (node (node (lf 1106053) (lf 2072827) (lf 1106053) (lf 1106053)) (node (lf 12148056197) (lf 9150593946049359642640) (lf 12148056197) (lf 12148056197)) (node (lf 57729259987013) (lf 9298276023513268551766) (lf 57729259987013) (lf 57729259987013)) (node (lf 1826911) (lf 7969822176946659196936) (lf 1826911) (lf 1826911))) (node (node (lf 9597722763) (lf 3178765) (lf 9597722763) (lf 9597722763)) (node (lf 131403384971407) (lf 116560447045686) (lf 131403384971407) (lf 131403384971407)) (node (lf 112713566560397) (lf 1130537656284774412) (lf 112713566560397) (lf 112713566560397)) (node (lf 16443547813) (lf 7674584206371291693076) (lf 16443547813) (lf 16443547813))) (node (node (lf 9346855575561) (lf 3293511) (lf 9346855575561) (lf 9346855575561)) (node (lf 11437512784544503578646) (lf 9371864809538799108124) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 46734814781461) (lf 1130537656955863062) (lf 46734814781461) (lf 46734814781461)) (node (lf 1957999) (lf 8707836089169320017990) (lf 1957999) (lf 1957999))) (node (node (lf 100615985488019) (lf 3473789) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685058205) (lf 98967723868206) (lf 12685058205) (lf 12685058205)) (node (lf 66526963769431) (lf 1130533262130511942) (lf 66526963769431) (lf 66526963769431)) (lf 69826975031351))) (node (node (node (lf 4630683653) (lf 2089087) (lf 4630683653) (lf 4630683653)) (node (lf 126456052433030) (lf 139648446742556) (lf 126456052433030) (lf 126456052433030)) (node (lf 57729796874249) (lf 1130493675550572552) (lf 57729796874249) (lf 57729796874249)) (node (lf 1144037465621446814) (lf 6051171644292049518604) (lf 1144037465621446814) (lf 1144037465621446814))) (node (node (lf 81000833945388945089052676) (lf 3440925) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7717969971) (lf 117661166649416) (lf 7717969971) (lf 7717969971)) (node (lf 8707854109071898083468) (lf 1130517865209397262) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958119) (lf 7305739405685070168100) (lf 1958119) (lf 1958119))) (node (node (lf 9731940489) (lf 3277145) (lf 9731940489) (lf 9731940489)) (node (lf 1405158271937331252) (lf 9150359766565317345310) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 121510599237781) (lf 1130533259848810532) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986896979) (lf 9076897090125446414440) (lf 7986896979) (lf 7986896979))) (node (node (lf 1286299) (lf 105562780467216) (lf 1286299) (lf 1286299)) (node (lf 12953575599) (lf 139649654702126) (lf 12953575599) (lf 12953575599)) (node (lf 136903762026697) (lf 1130534362313244752) (lf 136903762026697) (lf 136903762026697)) (lf 140204310323415))) (node (node (node (lf 4764803079) (lf 16980582593) (lf 4764803079) (lf 4764803079)) (node (lf 11745452171) (lf 109962706092076) (lf 11745452171) (lf 11745452171)) (node (lf 119310502109321) (lf 1130533257969762312) (lf 119310502109321) (lf 119310502109321)) (node (lf 1843409) (lf 8707836057283482812428) (lf 1843409) (lf 1843409))) (node (node (lf 112710479093893) (lf 3244337) (lf 112710479093893) (lf 112710479093893)) (node (lf 93089501971846011145191444) (lf 1753174) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1712209) (lf 882790749048438804) (lf 1712209) (lf 1712209)) (node (lf 15638241481) (lf 9076734923155465437220) (lf 15638241481) (lf 15638241481))) (node (node (lf 46731190509587) (lf 3195235) (lf 46731190509587) (lf 46731190509587)) (node (lf 1007679) (lf 138549069316126) (lf 1007679) (lf 1007679)) (node (lf 65426915254343) (lf 1130531062167699512) (lf 65426915254343) (lf 65426915254343)) (lf 112434676557187077582389332)) (node (node (lf 10551960965571011592206) (lf 6346391609265000529936) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1613893) (lf 9150485880549023481910) (lf 1613893) (lf 1613893)) (node (lf 2056413) (lf 1071984265065775208) (lf 2056413) (lf 2056413)) (lf 66528440164409))) (node (node (node (lf 9740205138888510980100) (lf 3293443) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130304812884133) (lf 138550143057966) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772246155) (lf 1130504670935449612) (lf 15772246155) (lf 15772246155)) (node (lf 7047258181) (lf 7231952417295469838350) (lf 7047258181) (lf 7047258181))) (node (node (lf 3154370575) (lf 3375425) (lf 3154370575) (lf 3154370575)) (node (lf 134702322458773) (lf 94568469331996) (lf 134702322458773) (lf 134702322458773)) (node (lf 123159329734800) (lf 1130538756333289492) (lf 123159329734800) (lf 123159329734800)) (node (lf 68726792233005) (lf 9076861034940148318264) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 954848892909928580) (lf 3482023) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 2056347) (lf 7527172396562072010796) (lf 2056347) (lf 2056347)) (node (lf 118211661586583) (lf 1130531062973005892) (lf 118211661586583) (lf 118211661586583)) (lf 139104664330421)) (node (node (lf 15100780689) (lf 9371729694952907980816) (lf 15100780689) (lf 15100780689)) (node (lf 1026937276964839556) (lf 138551887888456) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 6510321693) (lf 1130538762373087342) (lf 6510321693) (lf 6510321693)) (lf 136905775325369)))) (node (node (node (node (lf 1204359) (lf 2072701) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 86871887822876) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120453641) (lf 127553751703656) (lf 44535120453641) (lf 44535120453641)) (node (lf 6510338079) (lf 8560172030501967134728) (lf 6510338079) (lf 6510338079))) (node (node (lf 13624270987) (lf 3244303) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664260750) (lf 138550679928886) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 114912724033677) (lf 1130484879860072462) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449944167) (lf 9076861015148939018260) (lf 7449944167) (lf 7449944167))) (node (node (lf 44531361898505) (lf 3359055) (lf 44531361898505) (lf 44531361898505)) (node (lf 12282388631) (lf 9371900838335818137628) (lf 12282388631) (lf 12282388631)) (node (lf 64327403610133) (lf 1130511269615927332) (lf 64327403610133) (lf 64327403610133)) (node (lf 8523735087) (lf 8781623070961850581072) (lf 8523735087) (lf 8523735087))) (node (node (lf 118208171532423) (lf 3383707) (lf 118208171532423) (lf 118208171532423)) (node (lf 16980091037) (lf 7822239238048180518958) (lf 16980091037) (lf 16980091037)) (node (lf 103972048137830297584173128) (lf 1130537660177088582) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 140204444672243))) (node (node (node (lf 11074084997) (lf 17114783983) (lf 11074084997) (lf 11074084997)) (node (lf 1515657) (lf 105563719991326) (lf 1515657) (lf 1515657)) (node (lf 128106595147973) (lf 1130511267736879112) (lf 128106595147973) (lf 128106595147973)) (node (lf 12986944728738600517712) (lf 7969669056758351577100) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 95117487743115) (lf 3408159) (lf 95117487743115) (lf 95117487743115)) (node (lf 16308936883) (lf 139651399532616) (lf 16308936883) (lf 16308936883)) (node (lf 7449862225) (lf 1130531059349127182) (lf 7449862225) (lf 7449862225)) (node (lf 1908841) (lf 7674728330355460833316) (lf 1908841) (lf 1908841))) (node (node (lf 936828446616682632) (lf 3391835) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12416639157) (lf 7822230222052832739358) (lf 12416639157) (lf 12416639157)) (node (lf 134705007206597) (lf 1130537657895387172) (lf 134705007206597) (lf 134705007206597)) (lf 16577880275)) (node (node (lf 1286173) (lf 117657408552976) (lf 1286173) (lf 1286173)) (node (lf 12819292319) (lf 9371810779537410097204) (lf 12819292319) (lf 12819292319)) (node (lf 1117012018962530504) (lf 1130538760359821392) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 9372063017957968363734))) (node (node (node (lf 9597689991) (lf 139654890193088) (lf 9597689991) (lf 9597689991)) (node (lf 3020251149) (lf 1409068) (lf 3020251149) (lf 3020251149)) (node (lf 128107132035209) (lf 1130537656016338952) (lf 128107132035209) (lf 128107132035209)) (node (lf 942183) (lf 7674512145478718750734) (lf 942183) (lf 942183))) (node (node (lf 7526974222789667537028) (lf 3391797) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 101716973740197) (lf 1835104) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510223433) (lf 936833944576983060) (lf 6510223433) (lf 6510223433)) (node (lf 7449976939) (lf 9003056033251550101540) (lf 7449976939) (lf 7449976939))) (node (node (lf 10182836931262867980292) (lf 3178857) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1548459) (lf 95669054717996) (lf 1548459) (lf 1548459)) (node (lf 65426780905495) (lf 1130534360702631992) (lf 65426780905495) (lf 65426780905495)) (lf 136905641320629)) (node (node (lf 12819095703) (lf 9150296708473952649232) (lf 12819095703) (lf 12819095703)) (node (lf 11953940565910847266820) (lf 9298113881832055013440) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 2056415) (lf 1108013062084804712) (lf 2056415) (lf 2056415)) (lf 66527500640313))) (node (node (node (lf 1188989885118226436) (lf 3416479) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 1062952877763674276) (lf 109963242962996) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 59928820162629) (lf 1130512367516958732) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315693605) (lf 7969876223440722624526) (lf 7315693605) (lf 7315693605))) (node (node (lf 87420906365063) (lf 3522881) (lf 87420906365063) (lf 87420906365063)) (node (lf 9002839869819446395028) (lf 98966515908636) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839167571) (lf 882790749182656534) (lf 5839167571) (lf 5839167571)) (node (lf 139104127639725) (lf 8560181070686570725444) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 954862087519248516) (lf 3162487) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4362575901) (lf 8265060173910305767468) (lf 4362575901) (lf 4362575901)) (node (lf 135804653068439) (lf 1130534361507938372) (lf 135804653068439) (lf 135804653068439)) (lf 9298276040563618382004)) (node (node (lf 123155906789520) (lf 7379562399781945344016) (lf 123155906789520) (lf 123155906789520)) (node (lf 5839052807) (lf 116561923440716) (lf 5839052807) (lf 5839052807)) (node (lf 8389369933) (lf 6789032397843495747592) (lf 8389369933) (lf 8389369933)) (lf 136905641238745)))) (node (node (node (node (lf 872488965) (lf 114852565098911132447113276) (lf 872488965) (lf 872488965)) (node (lf 1499311) (lf 105563585773596) (lf 1499311) (lf 1499311)) (node (lf 48933703852101) (lf 1130480481410842632) (lf 48933703852101) (lf 48933703852101)) (node (lf 1040479) (lf 7969930263337716285448) (lf 1040479) (lf 1040479))) (node (node (lf 42333143932939) (lf 3195157) (lf 42333143932939) (lf 42333143932939)) (node (lf 4362444817) (lf 116561118134336) (lf 4362444817) (lf 4362444817)) (node (lf 130306960629957) (lf 1130493675953225742) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449927751) (lf 8560027923010472411158) (lf 7449927751) (lf 7449927751))) (node (node (lf 5435957257) (lf 3293523) (lf 5435957257) (lf 5435957257)) (node (lf 16577454263) (lf 9298275991627431346204) (lf 16577454263) (lf 16577454263)) (node (lf 102762974726248130400518164) (lf 936838892849070116) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139654017663206) (lf 9076843033735778336848) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 963857191810515078) (lf 3506559) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362592287) (lf 9298023799943902789678) (lf 4362592287) (lf 4362592287)) (node (lf 123709622509781) (lf 972891879123910736) (lf 123709622509781) (lf 123709622509781)) (lf 140204444672215))) (node (node (node (lf 13221601413) (lf 9408965512754617893054) (lf 13221601413) (lf 13221601413)) (node (lf 15637717129) (lf 1294366) (lf 15637717129) (lf 15637717129)) (node (lf 114912455614601) (lf 1130517864806744072) (lf 114912455614601) (lf 114912455614601)) (node (lf 1585320401323098192) (lf 8560027917512914272268) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 112711552835723) (lf 3178789) (lf 112711552835723) (lf 112711552835723)) (node (lf 1089971177462849682) (lf 136353133035596) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 7449698319) (lf 1098963530759962638) (lf 7449698319) (lf 7449698319)) (node (lf 13282196222757368004680) (lf 8560181053094384680996) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 10134659219) (lf 3375457) (lf 10134659219) (lf 10134659219)) (node (lf 16711622839) (lf 109961766567966) (lf 16711622839) (lf 16711622839)) (node (lf 9003002018649834406084) (lf 1130511270958104632) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2007157)) (node (node (lf 10537312397) (lf 138548129792016) (lf 10537312397) (lf 10537312397)) (node (lf 17114325151) (lf 9298059832039456702516) (lf 17114325151) (lf 17114325151)) (node (lf 761939) (lf 1130533263338471512) (lf 761939) (lf 761939)) (lf 9372063017957162926262))) (node (node (node (lf 10134610055) (lf 138555109933248) (lf 10134610055) (lf 10134610055)) (node (lf 3020201997) (lf 98967723868206) (lf 3020201997) (lf 3020201997)) (node (lf 8560226109437932765320) (lf 1130481581190922252) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1990885) (lf 7305649321597894688782) (lf 1990885) (lf 1990885))) (node (node (lf 7527046286980976582788) (lf 3211577) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 134702322573461) (lf 138555109113976) (lf 134702322573461) (lf 134702322573461)) (node (lf 53331750363153) (lf 1044920335634071572) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040943819) (lf 8560226100085774745656) (lf 16040943819) (lf 16040943819))) (node (node (lf 99516339626131) (lf 3309929) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564843) (lf 7822230229749414133804) (lf 1564843) (lf 1564843)) (node (lf 119311441748119) (lf 1130538758749208632) (lf 119311441748119) (lf 119311441748119)) (lf 139104933028069)) (node (node (lf 8191210140077751713934) (lf 7527046280379342618640) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 117111478853765) (lf 9372081002112122585152) (lf 117111478853765) (lf 117111478853765)) (node (lf 1728667) (lf 1130537662727225452) (lf 1728667) (lf 1728667)) (lf 16712130805))) (node (node (node (lf 9731907717) (lf 3547567) (lf 9731907717) (lf 9731907717)) (node (lf 1062952877763625100) (lf 123157382692916) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59928551661581) (lf 1130522263121756172) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906709733) (lf 8560226076996030562318) (lf 15906709733) (lf 15906709733))) (node (node (lf 96217938911367) (lf 3227973) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339772796951) (lf 9371765730346996776988) (lf 31339772796951) (lf 31339772796951)) (node (lf 16309199059) (lf 936833944711200790) (lf 16309199059) (lf 16309199059)) (node (lf 130307497500845) (lf 9076734940747651481668) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 47830836371463) (lf 3342711) (lf 47830836371463) (lf 47830836371463)) (node (lf 8389107765) (lf 9371900847131911159852) (lf 8389107765) (lf 8389107765)) (node (lf 9076798002144061571222) (lf 1130538759554515012) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2023543)) (node (node (lf 1351717) (lf 7896107262643771342864) (lf 1351717) (lf 1351717)) (node (lf 127008023044231) (lf 136353133035596) (lf 127008023044231) (lf 127008023044231)) (node (lf 15101305037) (lf 7674485120582419595272) (lf 15101305037) (lf 15101305037)) (lf 16712016057))))) (node (node (node (node (node (lf 155655) (lf 1040507) (lf 155655) (lf 155655)) (node (lf 12148121765) (lf 9298113855443775946768) (lf 12148121765) (lf 12148121765)) (node (lf 1646665) (lf 139652204838996) (lf 1646665) (lf 1646665)) (node (lf 14832738461) (lf 7674584199774221926408) (lf 14832738461) (lf 14832738461))) (node (node (lf 1138699) (lf 3260681) (lf 1138699) (lf 1138699)) (node (lf 61026049810447) (lf 105565330604086) (lf 61026049810447) (lf 61026049810447)) (node (lf 130306155323595) (lf 1071941932861472780) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906676933) (lf 7674521155976508391444) (lf 15906676933) (lf 15906676933))) (node (node (lf 783713206245908614) (lf 3211591) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 65424633258007) (lf 9298059818845317169180) (lf 65424633258007) (lf 65424633258007)) (node (lf 1089988771796639890) (lf 1062934734277804054) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1135037413930401964) (lf 8560226107782356140102) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10256777044239291965458) (lf 3375485) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 12953559213) (lf 9372080991117006307372) (lf 12953559213) (lf 12953559213)) (node (lf 53332287348821) (lf 1044943975603830854) (lf 53332287348821) (lf 53332287348821)) (lf 66528440148023))) (node (node (node (lf 2483134469) (lf 16980484285) (lf 2483134469) (lf 2483134469)) (node (lf 1892487) (lf 1277980) (lf 1892487) (lf 1892487)) (node (lf 57729259970569) (lf 698140414741495816) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114587351) (lf 8781623031379431981064) (lf 17114587351) (lf 17114587351))) (node (node (lf 42333143932933) (lf 3326231) (lf 42333143932933) (lf 42333143932933)) (node (lf 167130062749712) (lf 139650862661696) (lf 167130062749712) (lf 167130062749712)) (node (lf 8707800064226900869260) (lf 891797947900542990) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1908967) (lf 8560172038198548529174) (lf 1908967) (lf 1908967))) (node (node (lf 9731956873) (lf 3359063) (lf 9731956873) (lf 9731956873)) (node (lf 66524279136309) (lf 7822194193255813709854) (lf 66524279136309) (lf 66524279136309)) (node (lf 117112149942421) (lf 1044925283906158628) (lf 117112149942421) (lf 117112149942421)) (node (lf 1144045712696983726) (lf 9076861052532334362712) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1269787) (lf 95667175669776) (lf 1269787) (lf 1269787)) (node (lf 8523341871) (lf 117659421818926) (lf 8523341871) (lf 8523341871)) (node (lf 136903762043081) (lf 1062963871671484496) (lf 136903762043081) (lf 136903762043081)) (lf 140204310421719))) (node (node (node (lf 1105927) (lf 17114800321) (lf 1105927) (lf 1105927)) (node (lf 11745468587) (lf 98967589650476) (lf 11745468587) (lf 11745468587)) (node (lf 128107132035269) (lf 1044920334828765192) (lf 128107132035269) (lf 128107132035269)) (node (lf 15101272273) (lf 8707800028486463782924) (lf 15101272273) (lf 15101272273))) (node (node (lf 112710479126669) (lf 3326245) (lf 112710479126669) (lf 112710479126669)) (node (lf 64325255864357) (lf 136353669906516) (lf 64325255864357) (lf 64325255864357)) (node (lf 12322848423588385046542) (lf 738675560972320788) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 15638257865) (lf 8707800041680603316260) (lf 15638257865) (lf 15638257865))) (node (node (lf 7748434236364146507923) (lf 3514795) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1116998273120780468) (lf 9371900839435329765406) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 9003002018649834291348) (lf 972878684984377400) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 66528305913909)) (node (node (lf 121506572181645) (lf 85771570872336) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953559225) (lf 9372062981116543303732) (lf 12953559225) (lf 12953559225)) (node (lf 1827037) (lf 1130538760896692312) (lf 1827037) (lf 1827037)) (lf 66528440393785))) (node (node (node (lf 1630343) (lf 3227907) (lf 1630343) (lf 1630343)) (node (lf 95119232770189) (lf 117659421818926) (lf 95119232770189) (lf 95119232770189)) (node (lf 630859) (lf 738675560435449868) (lf 630859) (lf 630859)) (node (lf 1876069) (lf 8781388847497343172622) (lf 1876069) (lf 1876069))) (node (node (lf 25840603750411) (lf 3391803) (lf 25840603750411) (lf 25840603750411)) (node (lf 103915996881045) (lf 6641602571436743295004) (lf 103915996881045) (lf 103915996881045)) (node (lf 123159329734856) (lf 1098963531162615828) (lf 123159329734856) (lf 123159329734856)) (node (lf 68726792478797) (lf 9076770962947600744504) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 117110136348821) (lf 3285391) (lf 117110136348821) (lf 117110136348821)) (node (lf 2056371) (lf 7527091331768779194412) (lf 2056371) (lf 2056371)) (node (lf 119311441649815) (lf 972885282054144068) (lf 119311441649815) (lf 119311441649815)) (lf 136905641074869)) (node (node (lf 15100797073) (lf 7379481334988652527632) (lf 15100797073) (lf 15100797073)) (node (lf 954875284611965060) (lf 9150548940839411433544) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 6510321749) (lf 1099009161364930670) (lf 6510321749) (lf 6510321749)) (lf 16712130777)))) (node (node (node (node (lf 1138821) (lf 2089211) (lf 1138821) (lf 1138821)) (node (lf 15369412773) (lf 136349106503696) (lf 15369412773) (lf 15369412773)) (node (lf 40136939708425) (lf 85221278965768) (lf 40136939708425) (lf 40136939708425)) (node (lf 6510338135) (lf 7305793433487435923464) (lf 6510338135) (lf 6510338135))) (node (node (lf 11476770955) (lf 3195149) (lf 11476770955) (lf 11476770955)) (node (lf 12819226767) (lf 117659958689846) (lf 12819226767) (lf 12819226767)) (node (lf 130305886871693) (lf 1107970729880502284) (lf 130305886871693) (lf 130305886871693)) (node (lf 15369543845) (lf 8560027921910960783380) (lf 15369543845) (lf 15369543845))) (node (node (lf 1140973581) (lf 3342663) (lf 1140973581) (lf 1140973581)) (node (lf 12416639127) (lf 116558702215196) (lf 12416639127) (lf 12416639127)) (node (lf 64327135158293) (lf 828752501791981604) (lf 64327135158293) (lf 64327135158293)) (node (lf 8523735147) (lf 9076861042636729712710) (lf 8523735147) (lf 8523735147))) (node (node (lf 118208171532435) (lf 3506557) (lf 118208171532435) (lf 118208171532435)) (node (lf 16980091061) (lf 9150395804158429397038) (lf 16980091061) (lf 16980091061)) (node (lf 53332287332425) (lf 1071965573368102982) (lf 53332287332425) (lf 53332287332425)) (lf 113039213253971786519593014))) (node (node (node (lf 4630814725) (lf 14093884496544902529118) (lf 4630814725) (lf 4630814725)) (node (lf 1515685) (lf 94568603549726) (lf 1515685) (lf 1515685)) (node (lf 57730333745161) (lf 828747552714588168) (lf 57730333745161) (lf 57730333745161)) (node (lf 1843297) (lf 7674485122781442850828) (lf 1843297) (lf 1843297))) (node (node (lf 81000834017446539126980612) (lf 3490077) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11289920813158069854226) (lf 1638472) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 7449747531) (lf 972862741193359374) (lf 7449747531) (lf 7449747531)) (node (lf 16577781959) (lf 7674674287159932289060) (lf 16577781959) (lf 16577781959))) (node (node (lf 114908697043081) (lf 3293529) (lf 114908697043081) (lf 114908697043081)) (node (lf 1405189058262908980) (lf 9297933719155262193694) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 134704738771141) (lf 1071946881670430756) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577896691) (lf 9076870070726705397868) (lf 16577896691) (lf 16577896691))) (node (node (lf 1302683) (lf 109960827043856) (lf 1302683) (lf 1302683)) (node (lf 12953575583) (lf 7379517383576880857140) (lf 12953575583) (lf 12953575583)) (node (lf 136904298930377) (lf 1098992668690514000) (lf 136904298930377) (lf 136904298930377)) (lf 140204310323383))) (node (node (node (lf 1543626759) (lf 16980385985) (lf 1543626759) (lf 1543626759)) (node (lf 15772016811) (lf 112161729380396) (lf 15772016811) (lf 15772016811)) (node (lf 128106595131529) (lf 1071941932593037320) (lf 128106595131529) (lf 128106595131529)) (node (lf 843877) (lf 9002983962463372509196) (lf 843877) (lf 843877))) (node (node (lf 112711552835717) (lf 3260721) (lf 112711552835717) (lf 112711552835717)) (node (lf 93091568025198314593337380) (lf 136353804124246) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5436448841) (lf 1130511268542185492) (lf 5436448841) (lf 5436448841)) (node (lf 16712016073) (lf 8560262117887677497380) (lf 16712016073) (lf 16712016073))) (node (node (lf 46732801122323) (lf 3228003) (lf 46732801122323) (lf 46732801122323)) (node (lf 94905178124558540946620442) (lf 139648580960286) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 48934106488855) (lf 1062950677531951160) (lf 48934106488855) (lf 48934106488855)) (lf 112434528969722038816768052)) (node (node (lf 10551960982613777399830) (lf 7379409277394614468624) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11953940565911115726917) (lf 116560447045686) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 1810587) (lf 1130534363923857512) (lf 1810587) (lf 1810587)) (lf 66528306077785))) (node (node (node (lf 9740205138888510980100) (lf 3318163) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130303739076749) (lf 139649654702126) (lf 130303739076749) (lf 130303739076749)) (node (lf 128656552321162) (lf 882790748511567884) (lf 128656552321162) (lf 128656552321162)) (node (lf 7047258149) (lf 7674674275065304383502) (lf 7047258149) (lf 7047258149))) (node (node (lf 81604190059559036492267526) (lf 3408193) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 6936804533563976614036) (lf 7822203199355556839452) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123159329702032) (lf 738675561106538518) (lf 123159329702032) (lf 123159329702032)) (node (lf 13429788191944845590572) (lf 9076897063737167347768) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 954862087519248530) (lf 3195253) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9224227824150015983770) (lf 7822320301741961707564) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 135804116164759) (lf 1062957274601717828) (lf 135804116164759) (lf 135804116164759)) (lf 134705544077493)) (node (node (lf 15101075613) (lf 7379517363785671557136) (lf 15101075613) (lf 15101075613)) (node (lf 1630279) (lf 139651399532616) (lf 1630279) (lf 1630279)) (node (lf 6241820749) (lf 1108019659154571380) (lf 6241820749) (lf 6241820749)) (lf 16712114409)))) (node (node (node (node (lf 1204363) (lf 14020088513050675347548) (lf 1204363) (lf 1204363)) (node (lf 125905692565637) (lf 94568469331996) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333745223) (lf 129752774959212) (lf 57730333745223) (lf 57730333745223)) (node (lf 778327) (lf 7674737322161552801800) (lf 778327) (lf 778327))) (node (node (lf 7453250302387237781643) (lf 3293455) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4362461229) (lf 139650191573046) (lf 4362461229) (lf 4362461229)) (node (lf 130306960662733) (lf 698140415144149006) (lf 130306960662733) (lf 130306960662733)) (node (lf 7986815079) (lf 7305649325995941199894) (lf 7986815079) (lf 7986815079))) (node (node (lf 5435957263) (lf 3457359) (lf 5435957263) (lf 5435957263)) (node (lf 16577388723) (lf 9150548916650155622428) (lf 16577388723) (lf 16577388723)) (node (lf 51132995510293) (lf 891802896575283236) (lf 51132995510293) (lf 51132995510293)) (node (lf 13503584176538450182190) (lf 9002983999846767853648) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 118209782210711) (lf 3408255) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564735) (lf 7527136368864564609070) (lf 1564735) (lf 1564735)) (node (lf 12691900403601495457864) (lf 1107994370387132486) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 136905775538391))) (node (node (node (lf 13221568645) (lf 17114783967) (lf 13221568645) (lf 13221568645)) (node (lf 1908921) (lf 109961766567966) (lf 1908921) (lf 1908921)) (node (lf 110514274869385) (lf 891797947497889800) (lf 110514274869385) (lf 110514274869385)) (node (lf 1585320401457348696) (lf 7305649320498383061004) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 112709673787531) (lf 3440927) (lf 112709673787531) (lf 112709673787531)) (node (lf 12282388627) (lf 116561923440716) (lf 12282388627) (lf 12282388627)) (node (lf 7449747471) (lf 1062934733740933134) (lf 7449747471) (lf 7449747471)) (node (lf 13282196222757368004680) (lf 8560172045895129923620) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1204243) (lf 3473755) (lf 1204243) (lf 1204243)) (node (lf 136901614297269) (lf 9150395795362336374814) (lf 136901614297269) (lf 136901614297269)) (node (lf 121510330671253) (lf 1107975678689460260) (lf 121510330671253) (lf 121510330671253)) (lf 16577880243)) (node (node (lf 10478164980977407000588) (lf 123154966773776) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 17114325175) (lf 7896107282434980642868) (lf 17114325175) (lf 17114325175)) (node (lf 1117015867454570696) (lf 1044953871208480856) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 9372063017957968363702))) (node (node (node (lf 10134560903) (lf 1144052860462039232) (lf 10134560903) (lf 10134560903)) (node (lf 7315234859) (lf 136350985551916) (lf 7315234859) (lf 7315234859)) (node (lf 128107668906121) (lf 1107970729612066824) (lf 128107668906121) (lf 128107668906121)) (node (lf 1594336947366314084) (lf 6051207674188580175886) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 7527046280383705464964) (lf 3424565) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101716973740181) (lf 2031736) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510223377) (lf 1130517865612050452) (lf 6510223377) (lf 6510223377)) (node (lf 16040960235) (lf 9076861023945032040484) (lf 16040960235) (lf 16040960235))) (node (node (lf 10182981046450943836164) (lf 3211625) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1548443) (lf 9371729710346070769708) (lf 1548443) (lf 1548443)) (node (lf 103367511432038939215151126) (lf 1098979474550980664) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 139104664576213)) (node (node (lf 14966579351) (lf 9297870661063897497616) (lf 14966579351) (lf 14966579351)) (node (lf 11953940565911115702276) (lf 9150593972437638709312) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1826971) (lf 1130538761970434152) (lf 1826971) (lf 1826971)) (lf 13872496543863466164312))) (node (node (node (lf 9731907719) (lf 3449251) (lf 9731907719) (lf 9731907719)) (node (lf 1062944631225090188) (lf 112162266251316) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535388872717) (lf 936833944040112140) (lf 44535388872717) (lf 44535388872717)) (node (lf 7852564549) (lf 9076680867865308987406) (lf 7852564549) (lf 7852564549))) (node (node (lf 96216999387271) (lf 3547567) (lf 96216999387271) (lf 96216999387271)) (node (lf 9002857884217955877012) (lf 7822239228152575868956) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5704933395) (lf 1130511268676403222) (lf 5704933395) (lf 5704933395)) (node (lf 130307900154029) (lf 7969930296323065118788) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1237015) (lf 3211639) (lf 1237015) (lf 1237015)) (node (lf 8389140541) (lf 112161729380396) (lf 8389140541) (lf 8389140541)) (node (lf 135804116066455) (lf 1098986071620747332) (lf 135804116066455) (lf 135804116066455)) (lf 9150688575524852891828)) (node (node (lf 123158188507292) (lf 105562780467216) (lf 123158188507292) (lf 123158188507292)) (node (lf 12027736550504451858438) (lf 9150539935839179931724) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 6241755165) (lf 7674476113383164837896) (lf 6241755165) (lf 6241755165)) (lf 136905641238713)))) (node (node (node (node (lf 1409359877) (lf 16980549869) (lf 1409359877) (lf 1409359877)) (node (lf 1433735) (lf 109961632350236) (lf 1433735) (lf 1433735)) (node (lf 57729796874309) (lf 698136016694919176) (lf 57729796874309) (lf 57729796874309)) (node (lf 778271) (lf 8560226073697495678984) (lf 778271) (lf 778271))) (node (node (lf 42334217674763) (lf 3277077) (lf 42334217674763) (lf 42334217674763)) (node (lf 1369129474180087824) (lf 117660629778496) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 121509793800333) (lf 828747553117241358) (lf 121509793800333) (lf 121509793800333)) (node (lf 7986798663) (lf 9076536757075279380502) (lf 7986798663) (lf 7986798663))) (node (node (lf 10035389073414974177288) (lf 3342675) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 16577388695) (lf 9372062967922403770396) (lf 16577388695) (lf 16577388695)) (node (lf 119311307530437) (lf 936838890701586468) (lf 119311307530437) (lf 119311307530437)) (node (lf 1144045712696983726) (lf 9076861048134287851600) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 963870386419851410) (lf 3539327) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8523358271) (lf 7896107279136445759534) (lf 8523358271) (lf 8523358271)) (node (lf 119311441764553) (lf 972891876976427088) (lf 119311441764553) (lf 119311441764553)) (lf 140204444672183))) (node (node (node (lf 11074183301) (lf 17114833145) (lf 11074183301) (lf 11074183301)) (node (lf 15637880969) (lf 136350046027806) (lf 15637880969) (lf 15637880969)) (node (lf 128107668906183) (lf 972852292208517128) (lf 128107668906183) (lf 128107668906183)) (node (lf 15101321425) (lf 7674674273965792755724) (lf 15101321425) (lf 15101321425))) (node (node (lf 86321394720901) (lf 3195173) (lf 86321394720901) (lf 86321394720901)) (node (lf 1482805) (lf 138552156323916) (lf 1482805) (lf 1482805)) (node (lf 7449862215) (lf 1130537656418992142) (lf 7449862215) (lf 7449862215)) (node (lf 1621361843598311496) (lf 9002902910864219226148) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 12013707411) (lf 3408225) (lf 12013707411) (lf 12013707411)) (node (lf 12953526453) (lf 9298077834343338311710) (lf 12953526453) (lf 12953526453)) (node (lf 8117540287063797563540) (lf 891813891691561016) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 68727329415253)) (node (node (lf 12684861589) (lf 139647641436176) (lf 12684861589) (lf 12684861589)) (node (lf 1581121) (lf 9371846808334429126708) (lf 1581121) (lf 1581121)) (node (lf 761931) (lf 1071975468972752984) (lf 761931) (lf 761931)) (lf 9372058511608756486326))) (node (node (node (lf 1171591) (lf 3162371) (lf 1171591) (lf 1171591)) (node (lf 7315234853) (lf 105564793733166) (lf 7315234853) (lf 7315234853)) (node (lf 8560262138234951729288) (lf 698139315498287116) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1925351) (lf 7674584203072756809742) (lf 1925351) (lf 1925351))) (node (node (lf 1171471) (lf 3277113) (lf 1171471) (lf 1171471)) (node (lf 103916265447589) (lf 139654620758136) (lf 103916265447589) (lf 103916265447589)) (node (lf 12396644407632368042000) (lf 1130531059751780372) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16040943787) (lf 9002947957855609290808) (lf 16040943787) (lf 16040943787))) (node (node (lf 117108525670547) (lf 3342697) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564827) (lf 8264952087519248678956) (lf 1564827) (lf 1564827)) (node (lf 122610110881991) (lf 891820488761327684) (lf 122610110881991) (lf 122610110881991)) (lf 139104933028053)) (node (node (lf 10671595665) (lf 7822194185559232315408) (lf 10671595665) (lf 10671595665)) (node (lf 125907571875973) (lf 112163608428616) (lf 125907571875973) (lf 125907571875973)) (node (lf 2056395) (lf 1108015258624950299) (lf 2056395) (lf 2056395)) (lf 136905775554793))) (node (node (node (lf 110510650499205) (lf 3383707) (lf 110510650499205) (lf 110510650499205)) (node (lf 1433647) (lf 1474612) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947140) (lf 1044920335097200652) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16443580645) (lf 9002947934765865107470) (lf 16443580645) (lf 16443580645))) (node (node (lf 6420178585566483398790) (lf 3260741) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 65424767508531) (lf 7527172387765978988572) (lf 65424767508531) (lf 65424767508531)) (node (lf 14295916691) (lf 1130517865746268182) (lf 14295916691) (lf 14295916691)) (node (lf 139104127393965) (lf 8560262135479863541828) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 47832447049751) (lf 3424633) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094009373) (lf 9150593961442522431532) (lf 4094009373) (lf 4094009373)) (node (lf 9076770979996205891734) (lf 936857584546742342) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 66528440377431)) (node (node (lf 1315079681447600132) (lf 109960827043856) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 117661167575174) (lf 138552156323916) (lf 117661167575174) (lf 117661167575174)) (node (lf 14832804045) (lf 7969633025762309292040) (lf 14832804045) (lf 14832804045)) (lf 16711884985))))))
set_option maxRecDepth 524288 in
private def p40957 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42a602780890015429e3b882b50e1522564bc8894a14b159c20150a3802200340cd47e38e5e1f8c3dd50a192ce229284fc06108010be6106816905eb0be41a982f496c718a42be477b888e1a0436841a386ee0dc41b98b62833f068c00a819e8eeb04f40b5470b8ef619743ba47078e16196c383509d89a62aea84dc6990d794266347821a8a4f149c2f15097811a034a84ac72f0ee5424e397868b0ee542460c6814305ee0d1a78dc3b5077208b276fc68f043605740b3801901760fb276ecedf1dba3c6c788508f827a067276ecedf1db93c6e3e98f1a9e2f23ac4af4265804e09941014edf9dbe3c5c3e88eda9dbf1f543e78edea11b04f40b8508b82ce0bca844c08d01ad421e407880d10ad1ef639787768f731ee433087bca10b1ac41165083875a3eb2840c1030492023413d507f8bf617f41f64999933223664c088d8a0fb1e1c3c18a96a0f71aa441a87b6a0f309d413e824901a941de3db87b5063e15ea83ac08d01a941ce0d981ad01a941c627e873aa0df255c4b7c98512dd41b604681009e53092400c4eefa0b601ca773ceef0fa21f3c7734eef9dde1f54794497192ce25c2771c2b106dd1f163e387c51dc541ae1ab836904e541a6020816ca0cf1ab4332506580de22fe45f9063930a220a830c95920bf25e4466491b9276246a82ec06f20b724144c18880a01300548045059885a104c61c50579ab20b146745055889a00dc1f5505388961b42828c04107d526262d4885c90eb262443a904f927e18da4bfc375078521de43b897e902f17ac40b504d917a412e4c18904a093173c2f084a4a08f015c0425045936a26ac0bf89a2a0871a843685039902240e2820c66d083e0f4a81fc891118140f6390903b848e0dba81cc7310bc540de162866f0056081281ac66d08461af2819c13d02d912061dc810681bb119c2f4848081b3036400780dca06317fc1ec84a4a05f06ac1d280ed03a140b63b487570cc940ae4038783105d40a61c086ed1035409e4a2894711e524a640686010ebe20aa45bc557125222da0bac1a90c6e14540dc416f82de00440ba502580820f9a811c017002a18a408048658016219443150218dba11ba7d4c0651f51407e31c8833203b3cf449e4f8780023e1a7d4c5771f51406e1dd883ca0331a041f2501780ea165c7e48886a02b1a5435f50138cde080a808c7210dae09ea807c7b110b5236e2b2840290d7024c14480fe90c3236c46f886110d625d44ad900d8f26194c35e500b83a60674804c01702013f360008fcca00f0ae41b750058bfe12a278ec04102e13b8678e8edb1dba1f247704f1da00a3c443e68f1ca00b1f543e58f18a007159c2025001871e0e4c10d4fff90d624b42cb4f91835a3e427fec13d034120f6407883c9ff7259c46f4ff9808600627fbc4fb0bc53fd628485968c87190c24884e89fe710d47e94ff19fda1af27f7c24704e525ce4c2889c90df21bc4b94cbb997632e42f14fed9fc6255a7f5c68f00860fa27f4c93b12013f9e35584049fcb074c0cd801701fd3f8e4c288be92572194202892b1fc315242cb4fdf83a604127eec72f0f753f6e15f83469fb3159c7ebc43907fd3f5621d8fd38d4a10027e8c5670872100a7e7c13f06dd3d3601f82ed02e1231e0e98f4c90e721cc46340978366025a7e6c66d0d7a3f2e7c183d49f0f165c7c383d49f93259c4964fc7812a04027c8c5e306b20722459cf9111653f1616d868d0e661de27e1c20900313ec67d888b29f831c3414a487f90fe22ca7dfc6890e09205e40288169e9b040400b819a922f3d3448b4fbd8dae1c727ddc80f045a1ab4358883c9f731acc2004fb78286066a7dac13d03353ece51a81e314393ec64ca893c9f5f05940af80189f5b091c14a4fab8bfe14fa7d4c6af08093e9e2f58a2a9f4b07a40f78a149f471acc2024fa18d6608b2270c5fd09c212927cfc4fb0a892fee47e889192f222425e9cbfb10922f4a48ac99512293e764b3889e92c725e44b14f9b930a23ea7ccc0010ce61bc41e9896312f223f2493c995124d3e5e455893e90f321e448b487f90fe3e5649e86389f273d1449f4f91932a261a494c87712513e3e5218aa703c228b27c6c901127623127c5c60509553e261c38f689f0f23ec4c2892a9f0b235c4c088ac9f0723ec4c289569f0306bc0d981009eff1d141be88189efb1b5c3814f7b848e1bf410582749ef319fc3b986610da13dde33086630e393dd632c865b0e393dce43d898e9ee302643728f689edf1aa43db4f6d82d20f8c2a34f6b9e7a261a7b1c37b1ec53da612382789ecf27fc14e8b709ecb20341c986ff10551c9640287249ec720142fc874510313d867a783c29ebf23bc455c98b11553d76103838b04e523564c588d4891312242f14f5b8b1213d428d4f5987c600627abc1490e7a15027aac2b11ea7091c1c5836e9ea306a42fc81b89e9f3d1447748f581da273a392c5f910311c8e34583ea820f1c8c32f8724820b0414009810690fb21f447a494b90c2252c32b4f4d92da266a7a5c3bb075a21527a4c13d00313d1e27d85409e8b262c4c44f4391da3d064ca88b29e7f267445dc94711753cf64ca89929e77026413c4f39871609d2457c993132a23b243dc87b115d3cde30886389e6b06a42f68375037118f60d58615073a073a31dc469094516ee31e85bb0c753cce37183690bc5) (q (ReplayFast.packedGroup 6 0x1dc21e0c7bb063e3a62047cec5011e0f02370c7e51d990bae55886e121ed023e87e8ec7011e3e843c882ea9073144428a8eb520a23a32175c2eb1d32434c76186a5080210d475a802300ea220c4c288fb07aa0f4c284851308fa3a3487c8e3885d7023c7d090d31d861a946908d1d009601cc441888b11122614475893b11f624c44689107060a3b343f2910f0a92165c2cc862f080210d43668eb500461b8486b851322263b2c74683bf0e5e0bac16e885b0cca20e488ac24f06dd443e35284030f7610d43978eb5221a3b2a883d0d3009601cc444893b1102260c45088e11106261447d832f057e441c36790ce8f2309fc8698ec30d4a1f043e687d31d9a3b2c39787bb0aee3a640258073111224ec46882a50a730ca4548408fa1a63b0c35282fb0a721e4474c83150636023c831ceb5086a1002047c023011e01d40e2d06311f5023e6908d1d00460f541e9851300ea142423e8e8d111238e409e893b0072238400c832f011e0afc1b781c502e51e4617d90d31d86012c039888311162224440898511d624ec4c188fb126225f447088a106620cbc15f9107221e3b342a885970b32062c2f38615073a347c3f78ecb0e561e4c3c8869b203d443e35287a50fbe100c76584351d6a443601190d6a20f012c76191071d6a008c1ea83d30dc21424289847d1d9a3a3471c85510072062409b81bd02e5441e21a8ab08dc3008c1ea90d70a123b2c33f87bc8a730bec8698ec30d4a1f043e687d31d9a3b2c18f8317063a19fc3978e990cca012c0398883110226144c188fb114214e40c48549220e100c01190f68a731cbc6908d1d02723a3429c84050ad615c42f186e106de0bac41187728a7314e44108770a20f1a942a4858908060f5487bc4351d69434e352877f887e10021e0cec71d8a3ae41e08ec5009a440c03790d3111623ac487877f1d3242d476690f7009a3b14881806f111623ac487910d0f82220c4c288fb07ee152432585b30b6e1424225910ea2030104880477f809a440c03790d3221a222c475896b121e220c4c2894d220e3b3434f83f70efe1a9c10e86570da61b543908ec8a1a744343e0804d220601bc44588eb12d6243c88a8e99216a434c7665115911224ec468888b11d625ac48790fd0f820c8c8838ecd0d3e0fdc2a4878722260efc195864b034204f40a18a7105de0e3c42e51138d4e08b413f82a4a2231424298910f87aa3ad2886c7fb15ad442e0c1800b0396021c07481091cbd434e353822d04fe43cc884869d21a63b22884c3f70a921ee441688351d921b5438b51078fd61a9c18f8569045a1ee413f882d106a3b2436a869d0e2d440e00d8023003e440a882c6a10e41440e7468eb50a621a04880c44b07d543fe0e98e5e87833ae476183c121f643f611b8eaea1f71f0402687cd0fa601cc7668ecb11161a8c39788eb121e43cc18f8e990a9e0fdc87bc69d1d9220d410e8106a1e71eec83d85491d921a741fb4eef84fe0422285ceb91d8601347668eef21e90f0676382371d7201347618eaf00e6222c475890f21ea3b3444089831142222449d88d111c224c435380690a16397c1e08e99063e08b413f90f302460a8c1318e388783397c87a8ecd1a36153c1fb85970b321a7430885e71d920a4c84282fb0662062c1e0887f03a1142e75c804d1d8601cc44588eb121e43d476689311106261447d86a700d2037c2858e99063e08b486890f3026a43dc75a802307aa144c2848e8d21f306f401c9032a1ef0c7c3538681007a0fac1f485090bfe02dc2cb80190a9204f40a285410fbe3f7287ac69f0a9a0fda879c6a7063e08b486887e51401142e06f8eb9009a3b0c03988811306228444588eb1262243c441898511f601a468f8d1b0a9e42d41fb85970b323b3434e84c1097614242f38ec921e63ad422d802307a6435c285851308fa3b2c2e28e8d1c721f7c49981bd132a2c1445481b6a1e73ae4761854f0d4e1a0487981351d723b0c2a7803d07d60fb405b8019026e062417d90d1045943ce4d787e51412434408387b1210943c609c8182a1df0034345852f07d543b632585b2a1d71f042b490e98c9616da872c6a9106a439483d50e78cd21af2872c6630e4d438e2b1855d0bc543868258954a1bf207c86ec70321b7198c3b850d78cee14441ea50d18442087c10e845b08c21a043678e07080e10d42258eb91d8643447648eb90d3a013486b83f7120a260c440807100e6000c85e81131cbe16040e581d321763a6286bceb90a92153c86b8e98a1b3044c72f81d30b01435e2618e5f03a6067a868ce071d8601341498e5f022601cc44588eb121e43442a4854d1d9a435641a87b8a1a30fdc34f8ecd21a2434e41a8f76a1a31edc38c86648b03042c089906d1cbd15fe2bf85d10b01433e0338fb8a19b13ec2be50cb8e5e1a2c33250c98a260f5285cc053081a155485a90b90311431e345852f20a943160258189000601c285fc6970e5619ac3c985490aaa154475c8ec300ce1acc2018407086642fc2208eb512ae257470389851276012c01188fb11120f4c1ea806f08e21464085811302323a3472f8e39218700e4860c1bd20e942fe20384330d7a19b475a50bd8042007471c50bb87ee061485cd0a1121542de2a78aaca16b1a7c2aa83f683af075c84750b3a1360134858c95d215f01c4856c93b111142ae01881212111) (ReplayFast.packedGroup 6 0x44c60de80d4a25f04e40c45107826e04e48838018863b042c18e804b0092046474c8e5f222e38e286fc0391e91429635290a48c83190429685b8863b0c7475c90df22331a9488c50a5887e4292896c1d3020144ae0898e5ea1bf01c418e8eb920c7220c869898511f61a9476190df20c50c7618e85819d9a01340858d211a3a044c08c8e5f1c720234893890513062204894801b0046007c75a8e8d20b6006424f848d0282178c0ed8580a25301340385127a16a3a6488bc1d320d943ce47d898521a3220c038500f8cfa00f421a850b89420fa218ec50b1d72236c761831d11c2046471c81131cbe042c6908d1d218243cc75a450b863a142c470c1191c72008c00f8eb51d1a128482d450ba1fa01341f781191c72044c72f831d0cfa1a8c08580691a4234744708ec300e2220c445898511d623ec48790df222e3ad411690d10a1523860268071009a1a8c6908d1d111623ac48788e1045a0a3c14482931d921a741fb85490f761cdc1b7864b0792209c42e48e1911224ec470888b11d6243c441898511f60bec8078ad6a24b127c24685e2a23f1a0488f51198046418a887c56b0bc5442e81185e2a20f00e4746431d863a3ae446d8ec30216348468e81130232397c71c90c11d6a008c879d0df11f62614441807100963ea474c50df8046046471c83d307aa11c4289905b1d19430634084350a15236e351843f11b5416e01c810b0226430472f431d8216044c08c8e5f1c720c743bf4969837a00e406a450b811a00f41f483eb0032127c24684ff0a151dfe761804d07de1a8c034877f1d6a116c01186d100e219fc4418ecb130a23ec86b477f811a0fbc35186810da24344081450b8bc6076c080431d9d8e1a8c28587371a423474325831d045a0a24147836f079207040fd450b809a0c7411690f30f6e41ec13f890d105a3b2449d86d50d3a25a438b431d811a0874081408f9d8a023c353831d0a163ae43bf8ec300e6222c47589310d4e1f0433386cf1072437a414c6771d95142e2858ecd10523b0c1969017a0b601ca414c7fb0639142e3f2831c87831e54332432d809a43d218ec66707820cb48698ec30d4a0c7411b8eaf00e6222449d88e1111623ac4be8ecd0f9a348468e86d1086a3ad433b8ecb0a160bec7d0802300ea142486d90168a17194c327878f066220b41df881f10a90c76039888912762344441898511f6199c1e0832d21a63b0c3528d211a3a1b4421a8eb5004619dc765872f0cca1b6436d850b062e3e84887827f0ad615c415285e3077e1e4440f85fb10b90c5e18b831d06dd142e33388290ee61dc41c585090e0e11c41e8432d8d4e3ae4883850b0cce442c026910300de222449d88d1078219dc765832d045a09fc88c82a4a247207c3815119903e448a196c04d220601bc444893b11c2220c4c288fb078208dc75791030cce1b4417d86771d96199c40f91190cc61c0423883d10a121c2c89182bf0659448e1df864b10b9446640f877312020afc1df832ca20f3ae41e08667220e3b0c75c804d00d24462883c04d0782193c881806f1106222c440898511d6260c431890f11420fdc2a491030cce441c76586772217414c75a51078cce1cbc3dd82fb043a0c7c74c910b02723a34299879087833b1c3398eb51fe63ae4353804d1d8e19cc75a86711d96193c8838ec300e6222c475890f21ea3b34397864f111623ac48783f70a92153c1e05107809a440c225852f00de222c475890f07ee15242da40038d3e000a86dc549080925364c2894d0cad262649d897a9203207c4c4877090df21bc4804fe1910601b2175c53b05ca1dda001c04d0a9e0fdc482890b1306259c44088a500da000c0c4408f9d8a023c17590da9073100c41c8fe085d70bac35286cf080120e62848838a1bf1fbc7654f4b8dae3b22175d0fd21a63b0c0398883130a23ec1758ecd0f9a1a9433e8d211a3a448c17d8fa1080210d475a802321ae0f54765850900e909ae36b870480eb441c86f881f04e209ac8538f4b06dd01ce039800100e9448e4418889130a24ec47d88e1065e0afc352867d0da210d475a802321ae0f5476585092243207c385511f886a1b42175d0fd21a63b0c1758001009601d474c88830aee0c7c4c288fb221d0bae8698ec30d4a19f403988831116261447588fb1262447c175910f0a92165c28486d1086a3ad401190d70f223b2a175cec300e6222449d88e11106261447d82fb065e0afc175511f8d4a19f43e98ecb0f221b4428484351d6a447601183d4a2371b5c39050db9d8a436c75c804d0ff63b0c039888b11d6243c87a86e0a23301cc44588eb121e445c11690d10da1445e87a8ecd0d4e0c7c74c854f07ee1a7476486d7043a1c8286dcec521b6023a889c26104aa0d3a883d0df103e091c7ae870aa1ef094c38250db95ae3ae487e804d21f63b0c881806f111224ec46888e1111623ac4878883130a23ec3e0867d0d4e403c17d8329045a09fc14f825320a63ad41e984710e0a198c36b8ec90d3a0fdc3c390f31d99403e35391030f8219f48298eb507aa0f4c2848471201e3b343e38ecb103e414686d8700a01f1a9c881804d201e19f43e090531d6a0f4c23883d50a120c8c87987910cc61cdc76587050e021d1c1c982f114e1403e881867d0f821a9c8298eb507aa14243c88ecb0e8e0cb41df864b201e16ca3c8c72f103e))) (q (ReplayFast.packedGroup 6 0x348468e8eb90d32106c026864108ba0f1c2a4859f07ee24144c1888114023a3409e804120b640cc00c806f217a071c04890e2878f1904026830f00c6348468e81a1033e005c008813d0286072c7468a01110207540e989831cbe224c08984c31d921ab4116827f051603bc1b78089078e38e41a381c11ea6034c06d81e707b216ca320c04d0006106c34c830f00c627f42a483f7120a260c4408a011d1a04f40268d211a3a1904871889d003642f4048801894030134001841b061e018c6908d1d003e01bc08581130232397c71c81d31fca3edc435828f06de07041e381f293fb16dc0cf81e703a6397c08989fd140227bc3c390eb1d9943a60338fa2a0b701046908d1d0216044c08c8e5f1c72017c046905b0032127c2468141221522760018699083643a42a483f7120e261447d889d223d18967c1909a8b6b381c02585b5080e189403386b308663ad40118071111623ac4af915d1d9a45962b28404a2bb000c2198eb50cda101c34b86baa02f1b5c3bfc81f0e0118962da84071c0e012c00186b504823ae422e869911c242d41fb8ecd0a921ac418887bb0fc61ee432e87351d9619ac8b280030d3223841fb85491a4234743bf80410b660fb4312907f0bc6123485e91628b6b381c00186b50482405c17d85b522b93c5e78b888a8b6b012c00186990836238485a83f71d9a152435887e31d9619ac2da91659d1a007c8b1c07122c3222c475895f0d7516d63bf85b491c3000c20d8699121a241449d898312ba2204038807311c23b1c8afc6690d751dfe001841b0a1214c43bf8eb5004643cc1ea5017a02e45768678eb8a02f012c001841b15120c4419c821d1d9a2a6453090b50536405a887c571221d456e035826311132224151893b11a1429603290a4a2b3148c2f150538d4a4542762c11300d5000e76290530d4a000c203914ea2af17fc2a0515580b610028a9c4690cc945462038400a29f019c200501f8c26407a8a6c58f158d452e34d86d512ef1e4c4a68976a1830efc0f94961930a2582829ceb920a6000c8608ec2a0a7414c3fd8ec4a29319dc28c874ea28f260c449513584c619cc23e9134a28b04248a1c27f0545450600b8108a0a7414c75c51018d02440289fc1d3033944f6042800f225944ee131847d015d44e6131831d1c7144de01b8084a0a744dc8298ec2a26f000c860cec508324302829cec521823b143539053000544062989100a23f192c2dc5119932a23941a75111914a259c4435053881e3ad4047c68120a5000e04780670005440e3658664a1f71a9488f48a18efe415475a40039d8a000c047482987ee24144c1888100e1039e39787b4815b072c0824003846e01647578e071d7202b4031805f1d32397c073811300051b861ec80d480073ae47618e0700061b82073ce0700be397c0898eb91c0e02b47618eaf21f62b5a056c0631d5e011c74c80ad0f821fac3fa8ecd1d961a7c2aa8305216a1cac41440ad80be397c74c8047001a00540738113220601b4441898511f6223c2618ec9113a05b40da81bd1c72022405580ad04a611c4450844b1d6a11f47638f4b8cfa09aa450c9af03da16e244ec77f2221039e02f8e5f2206011c0738863822601b2073ce8d0272017c72f86a71d5e011c441888b11022614475898311f6218c44e890f114242d476680e708963ad489b8549223214241ea81590592199c3398ecb1d8e1cbc2618f4b0cc944de44089831142220c4c28863030a03a400540e79d1a04e402f8e5f0d4e011c87e800b0e5e088c10f87bb14c215240738184a257198c39051199d1a446476591278cee14641ea51198cfe1cbc3bb87710f760ac41c782ee80070c140014547806602122a1c5430b92151a884ce8d1d5e3b2c883c2f5059226a287ece8d1d5e3b2c17a82c914e943663d2857e811f3b1404790c18472381a831c5d90ba615e241cc47d104f098c5274653848e09da18ec031025a0212138c9831141023e762808f046e44dc757882704e20c7433386530c9e418c3e091190d4a012c038888b11d625f441c8ecd060a1e4c2a48551080610fc7614839911623ac49887c10d4a1fac3ef8ec31d961b3c41c4827a26e209c831d0d91d31209e18e827121a63b0c88c86530c9e012c03888831116261447588fb113a25f44138ecd0f9a15441828792904f044c72f827122321a9418e86670216348468e90c11d6a19cc33b8ec71d961cbc33288271d1a144c09c83d102ae056423881b5057e036437a8772904f044c72f810b007206f482d86f7212d09c613887fd1d5e418c7618eb9063a194c32790fd1d9a209c89550fd8fca09c2831c271063a199c3fa8ecb0ce219dc7638eb5089644dc285c03d0a152626329864f0aaa42d41828829921a26243c9477f8a6214cc4148eb485c30b8416b836e84e343f4085831d1d72044c72f81191c7209c476186530c9e209c3bf8ecc904f013487a854d0f9a2434482893b130625ec440879300e20bec182801f1d323a340e98fb484e30234026910300e2222c44088eb1306243c4b588a10d4e449c76681010206072c78d81d304fe0a2474c827105f6441c0c142718c9e0fdc2a486671a4234743dd86630e6e44241b78ec7104e09c4381431d863a3ae488c85811d32012c83180708b03046486c8e38863b0c743f28580a26f046471c51358daa1bc2899c2e502dd) (q (ReplayFast.packedGroup 6 0x5ac00b80d292fb000c4bac7d515ad239603a88e5015925ae220805b120b1aac20048e58882238e02d8fb88ca3000c3ea86511d85142e343850a919b0ecc7aa48a1928e23a244fc13d11991c5e15f8170815b01d4001889f015a3b0c3ea88e2815b227c3e080ad1d72000c38b8407081a3ad4298911e8e2f01d447180ad1142227c0018eb90d321c5c00187c10d320fdc2a490ec8ca31f2c76686b10ad20c7c32848e3846a3aba44fc89f00061ad475c8ec3082e23945588459015a1a644718e990a9e0fdc567890d0afe24ec358895d21fd238e44f8eb91d8602b409e88e3121a24ec4ae8003082e1a6435f48e580ea08d475c889f1d8602b475788e51d32000c34c84170a9e0fdc486893b12ba405481a909b1d923ad44c486ad21fe3b32472cec31d7204f4471890d1276257400184170d3240d484d90b721ce405475a86671d963b1c764853b0dae3c743aa906691c701d402c8003082e1a641fb90f50a923b34466c31f0341227e0568eb9113e101c001840d1d6a14c488f80030d32227c203840d1d6a14c48128075218e3b2c82a86590d0e3b1c45080750066000c02c808502161ae44aa8959130625e44ba88cd11c63a64472827f045a0bec85f8a0091cb01d489c82a291c704f48198019018e181c46fc46b0951227e44f8ad6914b0a6c535489f8ffe3abc44f8e991142000c34c86bd12aa260c48290ea913f01d402c88a100061a6444f86bc914301d400186670cda228244fc003027a01d4019869912aa256c4c18967120a237c1fb8549211e068417d832f057e1dd40b881df0b5a151a44ec00f02051e4e354889c8f1f0fdc38bc90d1276257435d40ad815a194e11a80748507189c80d40ad9d7202b476180031d5e1f5420b869905063a642a783f7121a24ec4ae871685073a3475782831d9a1ac400187d5082e1a643c8831f05fe3ad438b8955130624141fb8549033e194c4b58ec88ca73abc74683031d960bd41648a7e86071cbc86587190f7d0bfe01690351f0645da141c0030faa105c87a890d1276257400186990e2d02b60568e8d1d5e01d40018eb9081a3ad48638ecb05920bd40018eaf00ea3ae42068eb5218e3b2c3e88a8114023abc03a80031d72103475a90c71d961cac203803700b202143e88a810b0a1a6468f8d1b0c960c740938a7d1c72397c2dd893d132a264c47282ff05f608741978a5d11c60a0c14288eb12fa1e3c3c9861910650bfe2038059063a29c417f83032226291c44f85a120aa196434386530459227e1f88a7a815b3a340568e99113e3ad47578eb9005a000c3368699114a3b343e586bd12ae25544c2898311f624141ea83f70a1214642a48ecb0c961fc42d9493180ae049c80548a58ad20c7c3588fdc913f01d4863844d21f902b603a80591d723a3409c8eaf00061a6403a80ad1cbe42a422680831d6a19b401690b91d9a24c4358917d12ce227c4528fdd0a92168c1fb90bb031224340e5893b03ea25740da909b064e05527eec02d000619b434c86510d7a255c4c288fb07aa14647ee49319d1a04e417d8225043a45f44b388a50312060c2a480e31d5e44244d387e1050a26ec4988ec8a1533a3409c8eaf00061a6403a90fd063a431c71c8eb5004a42a432590b910e23b3447587e1121e16dc2a483f6815b000c74681391d5e1a6403a8127155e113475a866d005a02b485c8ecd0d621aec4ab8955130a260c47d890507aa0fdc28c85491fbb3b2c3f08fdca1730c1485c40ad800619b417d821d22fa259c45280ad030545f6001869912b61aea8bdc463080145e649f89239316248a8bbc66d219145be01180708a6f1ac418887e28a4f14dc29350ff8082000c35e90e70cce19ac7638ecb0e5e14ec86583ed0de61f743b843c78d2e0f1a82dc66d0d75381e1c7836e92d7130c87f493180061f043e88ecb0e5e227641a87b491270434037479180c60c7c842465180061f043e887bb0e5e3b2a2c0c6850f210f1e4af897d201901d68b78e07078e224c2a4889d1d72194474c857700063b343e48697113a3ae4033830f1f4210bc03a88eb1116160403940758006348468e893112be01d2328c003085e012c328807311c201c482d8e8c8ca3152444e8eb900ce000c2178d211a3a222c475893112be45dc7d086511d9a1a5c3e480758d7a439c2cb86670cd63b1c28480748ca3152444e8eb900ce000c217888b11d645dc7d0827f12d6257c35986510e2e193c36047178d7e000a328c0030f821f3c765872f20f61edc764882d0d2a1c5c32886baa2ef25f44af800305f60c4476686970f92403282dd05b00463ad28bac04b11c24444897489d800610bc34c804d113945ce0de816aa16f19ac3e7909a912743a444948e1803e01c203acecb0fe601d2449c0031c0e0f1c2c286b51d7211848b7804d00061a6421790b71d1a007c03888e1111643d44758ecd12be224a85bc003085e42dc74c8063061e3ff28b8c54f07ed45be00186b5048145b63ee8ecaa2d71aac2015169886610028b3c0910bc543b600187d11d9614cc876515d80c21012885c66d0d2a1aea1e3c3c71d8543ae85a8a018fce3b324fec66b0f86426a175c68b05d5227647083f691271ac418887e30d7619ac76546418dae20d438e45b58db2178a1e3c0030d6a09043ff85b51d32018c1e386b320050f1e00186b5048216d474c80631c0e) (ReplayFast.packedGroup 6 0x7d275ac4d70b313ace7bb87be9d631a1c1f64eaf8a9e26d2756c7e921a938f62c689b49c6f06f40b74a8f82f621924cac3050aa22a3a4c9c72f0fba1e4a4c5c47101ad261636b90ca93031aec360905b0cd61f5472d8e69218e39824a9c161028d254633587d10d79148e014852282230444557423f8a620faa088c003022201642018239132504464a8898b00b2100c4a88111000608fc4c28037218e013c0428235025a38dc0448981132a38f411f85090a62254c09c80250592002e00581589d3f00dc34083e89c7b3b542098ebe9c6f38f42098e3692a3000c02c84030472254274ec5551da53a6e74d854d1d3d3a6615981469d1f144c68d40e78d461f7c0734e8d8a7e3a2e2ec84a49ccf153c2a88ec08d831b0432786be9cbf022443246b792aa1ada391c53b0e4538e602d83fe9a4318ac0ee4d1f88d6025a68ecd171a32178a4c2ce9d08263a5a0ebc47707a5044611c81d7006200dc00d80570006261468e81111cc639747168e5b0d322ab429141119a3a000c02b81d7006e00c44c2807d096638dc08889ae9a3b015c1ff4aad9f06416a4c2c3ff047f261475e841f1d65075e02b800303ae0ffc556823f1a392ab65568aae9a3b39642598eac9a37416c336802d1f952ab602b83ff03ae000c11a899494fb16345564a019e82073a4caceb108263ab24c9ce63082639724c5c64b0ff616da0ebc0030472075a4c4c255058221a24c0c64b0b61148e23b904083af2abc02b83ff064602140eb84d50a46104c2598e628a4725441918ebd1d16107c75990c705ea3afc3e882c913020c7c0cf81e714f9075e4a8813d211e227c0eb81a1035e079c0ef8315044a16c43ba85310a66148c453852d05e20d641c5838f0bc60064236846b0cca1c1c34849858826102475b49819d7a3afc3358ec10c961a5c39585b10d7214244c049838d0e0fa23f5c6cb0fd61fd439d8664930341bc3a7497d816600624bccf75208525b67bb879292cf12cc2588e6692a3254475d84131d9d254e74784131d15002e7ce800a92a310a42088ebc88071acc201494f827a42420bac5ed02e924063428900928f1ac483b43038d520c0a4a2c41b216524ee01c8988927301747f248c780ba231a49bc8131e65227e031889e926b105c85b47c58f861f12499c805205124c630c902a81bb134406e492d9f4a3eca495c5ff1ed906e60d481b883a306ac0e8481d900a20720ddc1a9037506de0d481b6839f06ac0e741cd83560732418c807106120be403882e923f20147bf4819900a206240dc805103520ce403883291ef108c4c945818fba1602458c8f71161226e47b889a91d7251c4a2487191d621c2445c8eb1115232649d88c890db24ec436490d9276243244bc93b112d244e4b68912913325b444c48d79302235a469c98b11a521a64c588689223262c48848e7932a239a122c979048924664bc8918855f2614157488f930a223a42fc98310bd195e4a98656923b254432b48e9929e195a2e2c9370b89239e49985c491a724d42e244f9923e13e2464c91d09f10d3e474834e90d3239c1a742af91a60aba122c8c90489002e434800a90cf219c005485f90be002a436c86d001521c6438800a91f7207c34290dc91cb198c381432d88320cb2453c81120e1099633a826490d7187c817486180ca3f62415c0651fa11f8e02f886a828f06c40a3473b90221cea0e4c1ad03911b8e40986e283bb06bc0ee4725901a20aa328c3830e490f1e0338fa0830318147b240ad892a0fa2001c0031d7202b40288e5f00ea060402b83c70ca2020c4638653832e0874082465180ea000c75c80ad00a2397c093807500063ae405680511cbe060402b913c878f01d40018eb9015a014472f893103010bfe15f87748007000c0c086b300ea015c20040f181e2006213ec42305fd06fe42d875f10b1000e03a818108823b0c13e82351d5e0f1c09e80330d6606fc00184371d6a19b420380571f52101476685490d2e1af4430895b065e259c15f892d1fea05c21e3c07508823b0c13e86b3000610dc75a84070302015c7468513132624ac47d427d8302000c3ea87c90f9e3abc7668ecb0aee1abc18987e2837f000c03a84371d6a19b42208ec3080e060402b8d1d1a420bec3598fa1046a020475786511f52101476685490d2e1af417f895b1d1a259c09e8fb5125a006478d8597049a1424288903302e23b2c0df82dd06dd060603a80591d3209f40298eb90d66100400186531d5e01d474c827d009e397c0298eb90d66001c02c8407088210dc7618eb50faa19b40c084050a923e1c28485130a223a34765803301062394766869710c20f1c19788eb057e229c0b88187002e24e2472c6531d5e1f744be418180063a6413e80531d7201d421b8eb50cda194c75784411d861f54203830503023b347c3851122da25f213ec65300ea016405688e50d66454213bc27706aa09f24bdc437080124e60e58100914317141a788a1127124be211917691cb000c75788e51d863a643ea807514021a5c2a8830510c20f1c19788eb057e229c89781891d1a04dc01981710a12165c496892f12ce24ec4ad897b2019280605686b300ea016c2008ecd000602b403a84371d6a19b44728ec31d5e25f435987d50fba3b2c36088e51d86144400187d500ea02b402d895b12ce24b486d8596932700b48bb4989837a)))) (q (q (ReplayFast.packedGroup 6 0x13ba090c41102421f4479890c71e0625ac73584411e1e107c48c86e09cd7104409087d11e62431c781896b083e24647288059063925ae20882391e561a5434c8f2f12d63c3a729c02704ba080a716c02d058a0812504c64709dd048620882391e560484203844108a611347878f1f1e061894370ce510d3212cc7428a091cd504861188ed702420b1474a8411058e3cc48638f0300b2151c11c8f2b02663c7c20f86c112ae3e6c2918e9a824308e479582311dae19bc02c86e102423a52370c2311dae08e4795866f00b240dc7f189570dc21ae434c8e2c8dc31a4c35c412182423ee4787412180b23b5c11c8f2b1ca6151c09084130f1d048684d89571fc608140138e51024204bc3704f7f805e10341028fed2135394e2088407088211347878f03213600bc72989569edb0a8c83086c09d87171c2be4ebf87163da2208c4111cd53ad62598f0e8dc339a474244118dc204b475a81fd1e4e394413b825d0822020c37044119e3e10445264eb582661b8274ec4cd1e0607f47288277094e097423b8a4e9d3704b47284e97805e19ec86482c51cbb240c43982048f1f04cc78f46e19e4e1b843c78f0f0462397411c8f2a9cbb3b5c02b8699082e19bc72e82351dda1f5435e89571f363f8c81b8e95027a021438b8f030892006478f8e97057e0b1c0b8853b1e613a5e100825d1ca2023474d4e5d803600dc01980311e063a54728851304ba2812471cf9b1cb91e3e37080571e4e1e3c00d8037006a00cc0188f031dae3a54728851304ba238c12e8a051fa63caa502c4231cb5238e2038e5a8f1f1b847939047080e10dc2218f031e5619b411a8eed0faa1b044ab8f9b1fc623dc74a813d04622812370c78f1ca200c474b8f0f00b61b84795844301091b8674b8f0f00b6238c34984010dc23a5c7878e85087a3db478f48e39d2e3c3c02d88e30a923e8a471ce971e1e3c9c47184371e0619b421e8f1f080e08d41188e9d1dda3b5c4ab895b0faa00bc7cd8fc90b3213441e948e39d2e238c7874e979d561b84742804f1e4e153c11c8f2b046a08c434c84171dda3b5c1fb87d50cde3a5a757cf1f1e061a040564e9d846a40d43ea8eec9d3712cc7424e6989663c7a370c78f1ca23aac79382311dae39a4203823504723bb479587d50cde1b8478780530a9e1a641fb8e97a1c2426a370c407011a015401884371e06282434a8f2f12ce0a4c3704e698f1e394402a8e3980620212716c4011e1d1e3e7938e391d0a1e3c02a8e2d226e3c0a716c055013238b4734825d1cd708c476b4e69810a293401a82769cb719ec1018f8d07a938b620e842308163c7c7168f2a8f1f101c7558f271cb6046c78f843d08aa11247878f2b1e06014c2a786990cda1e3a732d0131cc73f8c72ec9570d75396e04c82311cb538e671c810f1d563c9c72e8f0f0afe3aba72ec099086e10f47818f1f094e11dc4d84e39821e02647938e390afe016c04280351cb73b5c13b825d134938e67558e391d5e3c3a433c89110cd39667ff890a882310a42088f2b1e1e016c7e94e57a2023c0a729cfe3040938b67ea8f0e955b3e744614a798a6605c2506c01702e12826017866f0d76255c7cd8fe307a6080c23882532155262e10183d304a6262a502ced70e2f00bc1ea82050a121c5a256c4070866416c78144a7894e172c256496d906a25b24c9c02d1d7d26065048a0d0b0e2812312c66d0c4a148a4b3c2930d5a08b24acce9b0a9e3a7248ccaad0a451b8600c80ff056e16be1da83208b53141439b81468a5b14b48ac411180b23dfc0888fa31cb9070628482bf02dd04461f785a91efe01640888407000608e411a80811cc6396434c898112aa256c8258fc90b5e398422c83031cae07044b3430380a645c20e0ce591cc21f5408d8e2d0216101c0e08e6b0a9a3ad20e0ce59193a326c44f831f0f22394c0d0830305220a2c00b81431cd20bd41b78515059207043708a788b5f04447bf80030b52259c11c8e63089a396c33684070d3208d472c898112aa412c4ab8f9b023638b4040810b0b5e395c02990b51cd6134c1e790410a1200b472981bd02de05b4159801701a60e2c4c982f08b5f046c716840709a619b41e790410a1200b487c8e528b53000c0888f7f1d2e39747328e5700a6101c11c82350102020c7318e590d323abc7308981089a255c4aa89591cb63e6c82589190cda148c85a8e2d1cd6259c76185a90b5e394c0de816f02da0acc00b913101a611c41c584df05e218bc3f085b28b5f00b482084d10b5d39967bf8e971cba01640888407000608e411a80810106398c72c86991302255c4ac8f9b20be3e1c730844d1cb619b42918e2d1f663b0c2d490f91ca600b4820847108ea39947e5827f043a0a8c0d08253002e035a7e5c6ad223516be4dd85af136d3e1e72e858508b23ecc7e58f871cd53f2e72c889f063e1e447298303220e39a27d9c96700053e9612680189f4318dc469893e9f0f15344da45a9880e14242d485ad079e13445064f7f8222000c0418f6d822e26e27b2c2b9114d3d5612786649e673e0c3604ed5828e0062769c53b07d93b3e32f87009d2f01647d14e679cce3a5a766cad71d9716345664bfb8ce602240148263015e2fec1e94ec98c5e07da763c53d02e13b0e3e587d11cd6264c7344ec188ea410275fc51307a13af63f788fa9d730edc1b74eb78c5e) (q (ReplayFast.packedGroup 6 0x43561f381591ca2048471590c7823201ca85fc5670866100a85dc3e71e5e262c79586950d76416c333866b1e063cc422290b18a5e409602183ea92d7012c00e90b090c3458403743ff9f060f4a1f3c98b1e56218475583ff1dae19bc1f343ff824238ac203898b1e5610b478f841b1e1e10bc79384271e0637946f08feb090a1244321806707fd21864c58f2b024238ac2168f1f08363c3c21788611e4d0f9e0ac8e51080e262c79581211c5610b478f841b1e1e10bc79384271e060f9c00e804b00d60484715898b1e56109c781842f1e4e106c787842d1e3e101c0ac8e51003a37946f088831fc60814033896b204a190c24284010cb2197c1f4800f08dd4096248852907ca40943458e9505963cc24b5c1211c56262c795841b1e1e101c1ff46438abe15642f143e7824238ac6f28de10216043474280610c920ffc32184e90abe1564133c4850bc505664c58f2b024238ac1338407085a106c21784271e3e3c3c7938f03007a125483b8feb07ce199c32c868b1dae1424298882b1e62008474a8eab059604e40ac820484cf3cbc4c58f2b0d2a0484715896b1dae19bc1338047009601247558e85011a1aec4ae90ad00e604748218f1e84cf262c795896b1dae19bc1338f2f0d2a04848b18e2aa17311c41e94fa38246445a3bac039037a43e43ba8509057e39741ea496b84ce04847158fa31d0a01240388fa31d0a25ac7878f2f13163cac34a90ad12ba416c35d8f030cce41dc25b8f1e9f4700ec133896b1e1e0484715808d00c2006409b812320da072c7d18071110209c48548549031e06147554fa3824238ac0258eab031e3e8a854c0611f45126601d8061011a00640a08de51bc2042c6f18f1f20da023489881db093212226f1c121023a38aa133c96b1e1e048471580231e06008476b868f20ee3c7c133811d2151099e0908e2b003e3a540118f0300423b5c4b58f0f0d1e41dc78f8f2f096e3a1404680611ff204fc6f1810320da0ee44c58f2b00361a546f28de10d761afc33587c11e6214ec176870b04360e4c133836ea153048472b8e2aa12345a47935077886202b26f1c98b1e56006c0908e2b00423b5c0118f03003e3a546f18f310cd6042c79786950d76395e4ae90ad00e5378e347853b05da0fb4064821a92d73cbc4b584c309623a140928f1e92d70484715804d1e5e262c795869512d6006c01e8f03155b19b48b1496b9e5e2ab44b54ddf8cda1712556c08d024238ac7978aad0046007c7818e952262125483b4aad811a0484715804d1e5e262c7958695155a3c0c6f18f1f092a377c8988f271d2a2384440904b06063aac02f912c9bc712c47974ddf888a192424a84e8955b0484715804d21e6262c795866d024238ac02680991e5e1a546ef8de300e2220482583f7097212fc25885c4931704847158aad1cae047408c8f1f1ca23abc787804d1cd641bc78180232122114479390a9131542de02e9042a153048471580231cd600ec01c90a91dae3a54859c67b219142460908e2b1cae047478f81191ca241bc7818023155a3abc7878e6b0216424401d80391dae3a5433d90a921920f4c79384710c9213a2854c1211c56008c735804d21e542460908e2b1cae047478f81191ca241bc7818023155a3abc7878e6b009a262e03881211c56395c08e8f1f023239448378f0300462ab47578f0f1cd6023408588831f363f8c1198ed70cf6262a837c681088e02b272bc1211c56395c787804d20de39ac20c840f1ca23c9c781801d22023a5483888831fc608cc76b825d03fe0b148305071824238ac728801d00d541be8378f031e5e395c78781211c560134119907120ef12c478f50718d02111c0568e51024238ac76b802100de220c7f1825d1ca607fc33c82371e623bb41628e950e47010439140ad807a02b2837cf2f1cae3c3c34e81211c5601346ef8de3004601bc25c84bf0962220c4408f9b1fc6412c1fb82331dae19ec72985c587aa0f4c2f784f50906244c2e25043825644b272bcaad024238ac7578f1f1cae00040258eab214a3c9c21580731106410c7cd8fe31e0641547578f1f024238ac8528f27085601840eb906f1ca23a5404690de9caf04847158e571d2a007c03588831fc62ab48218f0320aa41be33d8e2d20c308dc776504380c23fca72bcaad1d5e3c7c03081211c56395c82180231fe63c0a72bc1211c5610ac2108e571e4d410e5568eaf1e3e01840908e2b00de220c4428f9b20be4184728808d0072410c00c813d1d5541867e984351e06075c82ac2331dad3a6e3408e9aa08705dc55680610d4a023401c9043045a006415b823706423c6c084504380722ab413f82a304a606f40919096955b2ab4742502fa1b60622815d00d1e623f961638fe4a01b19fc3f786d0955b3cbc25b84c3201a2ab478f5029824201ac715500d9e5e130c78780671fa5402e856806a9fff01947e94ff58cf60f4a757c6a51d5d3f9633c820483af19ec0eb4fdd88d21b8a7ecc2b106412ab621d8f0e82b32ab40ac4fd18a26396a735c1211c5639ac207803d1e053ece0308fd29f0f10947934eaf8876427a74dc43507d139ae0908e2b080e10542078eae92d7130c74246e18f821b82471c89d01091e3e20986ba8243048411a8eec8dc319242db412184720482208c8e307a50486795841102421e3a208cf2b0822048478f864708a6) (ReplayFast.packedGroup 6 0x3a5400f90df21f912660c18f0f02b21aac004806122a2048471584ad0932394400e90af1e56060c78784ad02b21aac004806122a2435224cd0251dae3cac0ac86ab001201848a881211c5612642afce570d8112b68128ed7007e00240c18f0f00c2056435584051f0e3cac6f28de11bc63bb43ea87d11e4e3cc421984390abe167c34682ed1e9a12b432180170cc611bc71b84a69bc740941178ed6951f378c03942e3827e0af20c1c009024238ac0c1801d1ca2023400f8e9500363cac20d869902b20b8c1fb890b121e4284445805f223e006417d813d218a3aaa171c009024238ac0c1801d1ca202348128ed700463c0c347801f1d2a006c795841b0d322a3c00c813d1d56153c793853107d643ac2228f1f023a38dc17182ed21e63bb479890ad12ba254271bce3704352a3e02f8008830704847158f2b08361a648128ed70012056487e8883110242b4825827112ba0fdc88383031e4e43c402f8293045e447c77682fb12a23cc40048a8f0396060a547c1091462021c54750f18012056487882fb223f017c4b350f1a04a3b5c0908e2b1e56106c87e888120961a6488383031e4e0fdc856895d04e2220c004805f045e3bb44a88f31223e060e87881831d2a04dc2998f4ca23f09fc0e5817b0212021c4325107a20e3aaa884c1d32211444e7818eb51e4d442602e91410349441e004805d024238ac795841b21fa220434c904b07ee15240ac89670526441c00b818d0211441e004805d227d43fe1c88172a1fb04840388e2aa07305040b550258012017c0908e2b1e564094787841b009a40e472890b18042046483290eca073048471590251e1e0134795800902b20234149810302163cba812c00902b2018481c8e51011a0a4c812509192ce0a4c0cb8108a0733cac0ac86ab001201848a881211c5600840fe811921da09044628967215a0c3c037804b1d5540a604690258246040a805c66f0d753e1e03089049d6b007c47081c5125d3a16856895d0f1d02b63478445015939a615f820483830f540e082049413042c5044e3781a205ba411cf170d792086330912a8dc3007c21290c882b71464164815a8c7f0b140ff43c98d1e4092004c0091e560f2483042918cf20b2c14843c980123cac0908e2b1d0a044c0ac86ad0092208476b80212052220c7cd8fe31fca3cc437083c91e060afc162867b1d2a394c31f8e371ca11c5e33d8716904300241198f2a8dc31a041e482c5058e3a54798853b00820fac21a84471cd23c3a31fc1211c56008c28485331f0e0f5224fc73305790f260908e2b0042044c024806b11063f8c7f28f31040a07fc33d825d1e0639448378f1f201a10d475a42eb82b21ab409088211c550a461028157a0162312004c1211c563a1408981590d5a01246f28de100123c3c033915102ae3c0c011806f11063e6c7f182eb080a100421c8f27125e435c74a8f31093e04f40a0813f0afa20ec31f810705220a2c1b788230792216224fc66d024238ac01183d50a123d3476b90ed0e2e00e472842eb824238ac0ab8f030046056435680091e1e019c8a8866d1d0a0124089806f11063e6c1e986b51e3e101420084630b4608fe2688ad482af056435680091e1e019c0908e2b1d0a044c024909102b21ab40339151024238ac11f806f215a257436087c111063f8c6f087d50f9e3bb4798822f1dae19bc809820521da094c15f8e51007a0bac74a849f0a1214d429286e102ae0f6420046e182b21ab40338de51bc243f224fc03d0d160fb424f877685d700f434582eb0a760fb424fc48d093e40e441d8f76847f0564356806722a20484715801b0042007c76b8e95045e1a3c7769107086608fa004c1211c563a1408980091e4e442478186e100423b5c11790ff1dd91b8674284b31e3e111437086670cde19ac76b90b11e611b860908e2b08361a647428049022601bc440904b07ee15242598f1f088a42b44ae86e1213544260048f270d320484715841b1d0a044c02480230cda01bc4418881215a12cc7cd904b12ba3c7c1ea83f7213614242a490e18f82191c2d940098d320484715841b1d0a044c02490f3110622048568f9b209625741fb80091e06008c33690350b120f52004c1211c56106c34c8e850092044c879888120960c0c755806309663c7c1fb8549215a25748a388831fc6056435690e11dda08bc1878ed7045a3ff4010866f202643b413f8e952136094c7288589007a12540ab813700124422870c1211c563a14089841b21c1442607781cb0349441e79390e1a1c243ca87fc1211c5601247978ed700861a3c88390ff07d5441e0908e2b0a5e14c47988e950cd61f4400f8944a1ff111473450fd826e04e400c8eab0122178c2b9840482af25cc4328157010e06d406d50f3824201cc71550ed8cde394a875c68f00860fb2810c0912041439e21c8400a1c31f5486fd0ad21ab257436050bba0be0a8a797c699083600844c5c66f10c12086203841b229e3c3a321c5330fe21c2c41085e30c8640e40a08506895b14cc2d3877687cf198c32d877682b33cbc4c58f2b02b239441f384ad1dae224e33786951cc6394a35fc01d0092224a256c6bf1e4e4354856895d07ce3cbc4c58f2b0d2a416c35d90bb1e06199c3358f1f00863cc4258852f1e1e12b41f546bfa1aa42b44ae83e71e5e262c79586950d7e43763ea822f1dd9))) (q (ReplayFast.packedGroup 6 0x467433a82651182258c378847920be46c43778119054e46740d981af0dbe042465546df86ae0da413c83bf102a175c1af86df107a3eec3cf864d10b924de09580fe8e270a841ab836904f2467c4b291ad233a173c2eb85e10bba24dc60d86d518ce19d400d82031182258c3788fe312ae231485688bd04e20d5c1b28b5318fe1a9c11b822d18d61c4c8d28b6512961ca4332867f19160bc41638b6096cb1a746398eaf23551c4e6358c6706ae0d94020868118be0bbc33282c50e522d444a5869b0e26323c3d48b6496a71a5435d8407084e106c2178c6f18e631ec02090bf08060f1c62f8c630a920bec025912e85430d5c1b48279233e25948d6919d16a6319c33a80370daa006c0d681af040623044b1905f0de246948d08c5b050a0a8c150810b218146860d981af23412d4e2e785e1233e00dc255835706d209e44b291ad0daa46740d981af16a619d413288c112c6417c89a86f1234a46c48d08ca2a3630a1408782a296a700dc0d981af1a2611f45a9828500fa03fc64d51ada33a34bc643801b04ca231485691ad006e313c2f085d70b9e17740d981af05d6042465d51ad990e17842e784ab1ae6465e23e8a4e92cb0d5c1b482790bc206c42e781b31ff212ac4b28d731072321a4b2c5cf0bc206cc0d88ff90956467c1ab836904f200fc01a81b303623fe400d820d232e259461981b303623fe411782331ad61a548d6915f235f3c5c86351ad86be0d94203841b085a10bc6af8d631ace0f1c20186b310561594190496584c606b423e8673226a2bac5ad89651fd20f4c1eb8153184608cc2138cdca32f06cc0d88ff918de19cc1198c7f0d2a465a8d5c2eb18b546768d5919d190546ae12e82631a5546a60d981af0211469e1ce83c2a34b469423c847518dd469663b847d1ac504a60948f80a34704ac7c051a1825203fa8cfc1b1036600628cec25f18cd466e0d981b10d2a465c00c519982163e028cbc1b303623fe4637801b006a306c21386bb232b25748569193836606bc03982eb0216040462d4e598a9a396487a5191843e0884202518f815206ea8c6c6870d0a14f2478c6290f4a065c2be430987320c241e188d991b223c28c5c8130dba178a8c4c18f032a0062469c613100e06a42f688d2a30f15fc2c184fb0b71461627d859f0a7d460e1268294890717a424151818eb21dac332517f8c2629e480e8636a2fb198432c8776a2ef118c22d86a5080945c62f6913c94f30e8c53c516d8bda44f48b4cf970c6d458e26b861122b317b489e8f970c71226e44d8948a29f03340e451478bb2174c2be514183a244fe7d88636a27b0dfc05081baa27313bc2534f079df2387c2078f06a26f40842f145578f06155a898c12505292f963a2874717c944b62f5891ea257140c0a35113875218844194f0f82923c3a883c2e50ee543f639b82e29f83037c7e04a798c2629e2499c5f51265120e23384828aaf13d42c485569e9318647a450f3873e20c2878c37d0e96206286ec20705660bba850c0c12141435612383bb0529431610382eea14302d400c50718ba612a2830c68707d541563108a8ea05717642544999933220c2812c46708fd3dae79e8832924b22c44924f498f0620c2798c3830bf21b9440d4f2b903e09d2793c20705e13c7e27d857a95e7247c5794f0f8e7a0bca781c46709913bb602f80189daf263c47586329d8b032413c4eb38d523aca755c58d0b753a761d488311e7e074274ac715106539ae4cb8e519e8a247a71bc833122e1322715c36304e9381e2f88743103137963a186509bc73dac40c4b83875a0a52290c5210bc52d563c68830951f0e8c53cc7851061282607c8294931b11bc2f14913931a244c241498384e6092c38048b98082260a41dc6850ee6198c380480182ee1df419046df96aa1c545c14535913222e2256c67b1ca512664d380ed13450bae0248ec4838f38b445f8072830704f401c8a7882b300bc7f28f8d21ad048601c8173035a071c2f140098306418400484ad0a6a056424c82eb03061a840908e2b00e2220c7f1902a801312b429a8159001212647c38f0f05d6060c35081211c5639ac2078419082a3c0c7938f1f0ef620043fa8eed1e623f9446290ad141241c2329c7fb0ef514d60c181210a6a38aa292c05d1e91126629281830932111c78f840702422a3c71545a3823a01ca292c183024238ac292853580424152292c1830a6a1494830453580120a4c0ac4525830605643508721020e198c36e86df20aa060c24c88831fc61b3c366800902b237946f08fe51e62447c1db85a30a6a149441d85e28b471ddc3b882b11c0d1266004805f1e0604847158023080e0bac00484991dae19ec3218e51011a048c00485a302b1190e729811920c9168e1498102895b3b5c24cc23303050bae0ac81830d4200240908e2b008e012c0268eab1e1e08cc7c3843b086a3b5c20290911e3e023474e4183801205640908e2b1e56409476b8183008e012c0268eab1e1e08bc356829305d60f1c77684050ace194c793810b0faa157a0c1c1831e1e3cac24c8e950c863c7c0ac86ab001201848a881211c56007c87e88831f3610147c384ad0866168c781866d047e0f4a256cf2b095a409476b90dd1e4d190e0ac86ab001201848a88f87024238ac2188439222512b60c18f0f1e560564355800900c245440908e2b0932) (q (ReplayFast.packedGroup 6 0xd5c1b48279233e0a845bc8c0f0b0a1454131801b0bc2069c0d685cf035e133405583cd0ce611f42558aeb164a19248d18b75183e18542f686350112043c4b2893d015e101c4468891120a23f461b83d71d82217c27b84bb11cd02ae1ab836904f2467c150800516f21454131801b16ca30cc0fe804104ca11144828c371d82468c60f8089021e02aa760c1b300a2014c60f9043184d02ae611835706ca22f4460885f112202ac0a6814b14a2291c29782f696f314542f085cf006e12ac5bc892f835a06bc4974b79806e098c4b0492f82661b7e32481f48a2b006c2f085cf183600dc01a8033095631bc8ce8c6718be145463f86df125e25868d28a4e925f1a8422a900c8dbf317c6338c6f06ae173c1b285dd19160bdc2a286de8feb19fc3fa86d08a2b19cc80988c51fc63fa44ab8ec1125e31dc63d8453120a31cc20686990d750016150919f003600144b08c730d562de463f866922b614544628401215a101c8c9515b803606c40d98ff9007e31bc62f916118ee04748ad5161884e1aac200843918f624bc481888b2325456e637842718ee3b045fac903111601ca5bcc2a1000a258463986ab233e17840d885cf03663f542548b791ff200fc63791a518be1004202843f230a31ec2898bf496f3001463b811d00d2467c00d81ad035e467463386750a2a230482f82a705460efc13f91a9026a07ca4b0c0050542467c00d913518b6044c4308c7f0d4225842078415083231bc63b865318f5258600d811310c231fc026806f11063f8c1198c670cea14568ce820318cd0016150919f00360d5c1b482790232001428a896116f22184729d13519652186026866908361a644304b79809a046400d8b791ca635ac0218d2702ae0992729c119081e25925bcc66908361a648b086be92c3006c4b0811904c6361c5bc888311960a8c13f91a905d6329a5bcc6690bc206c42eb85cf0bba06cc7cd8fe304ca34747fc8d5f08fa109c1e949618bc2173c3558401080e10c421c84ab12c2468c13191971945258608c8965009235ac6b386690d7e190c8568d1312ba08bc36087d51a751456002811904c6467c00d851508f246946d18043000643b446088c520be42b4151827f23520bac65545158bc2173c254835706d209e4413400582320a848cf801b12c219d472988c5215a14545ae86751ca6231485688c111220464131801b16f2101c0358005009202bc23c91a096f319d472988c5215a2304448811904c6190c35f8005015e11e48d28cab1afe10d47c3451592c219d472988c5215a0a848cf801b036606bc7ea85150c861afc0268bfb194d14568ad86751ca6231485686a10232006c28a8b5d809a01aa28ac5cf06ae1c9433a8e53118a3fa4131801b06d209e46c985150ff617842e7808f0956357c23e83d716f21d0c5bd45159b2607f41ab85cf06ca17746c184251abe010417b8cd10a820b2c28a8b5ca2b719d472988c5215a2304448811904c6006c8ad91b3815e001403551ada35a35fc2158d82a35b105420c8d9ca2b719d400d847922b6466c2038447086a190c0268d7ea34332ac7c38d7ea3371a84806515b88fa19d435091a5201a101c21d8643009a357a89dc3d3038a01ba4b0c2a10466258489ac1b3035e2fee149810892c304641318069233e006c64d8961011244d4441888f015e11f4689844717f544d600d82ea97f711c45b3c64d09cd259623e8bfa92c30d5c1b482790bc2173c2548135000611e44ee4713896230ea36fc51905962d72150c36906be0a8414a827f233e0d5c13c81b3035e1b7c4b2801b0e26258460d8037006a31bc8ce8c670ce60a8c1018fe31195258613182a3119625847f1913504ca2d965b28043006e30aa5b2cc33006a344a389c5e10b9e321c6278263006e12ac6b9847d00fa277236fc36906be0a8414a827f233e006c389919d0dbe19d410188c120be0a8c1b4835f23320a52389c36906be0a8414a919f06ae09e42f081b10b9e06cc0d78ff909561c4c4b2c10b02011c4e01f81b303623fe413f801b0e262d945b3915b12c9430667a8d3b1f330c3c851496598de103c4b24b67836606c47fc806f110a417c151826318de19cc8cd823318fd2d9613f8c871ae6098c23e820d043a08bc1198b5b16ce354c6e68327084e3db2389c1b303623fe4002871300e6220c4428f9b111e417c5b28c87227635ca5b2c04b009a2d94151826318de317c63986730dc21acc1e98c7b105646925b2c6d518c633d4131847d1f311c4e026840712ca1c4c3778d8e92cb101c3778c728e27098c15188cb12c244d46af86ef8d66427a36fc01b0bc2175c2e785dd233a319c08c8b650546234485690c700d6101c02690c08543259415086df0e2630ac08c835706d209e48cf91ad233a006c0d981af16ca08b48d091b3110a417c8d886eea36b18548a051b38232467400d85e10bae173c2ee82eb00d6326c0268d1d1d5e12a400191ab88f2293a8d0c01b185604645b282411a4e0c3c677804b00d61a5433485e10bae173c2ee8885215a417c4ae91b10d76326c203841b2183427c68e4b658d261acc3538d171a4e0134334841b10c12d4e78b806e8ddf042464d46df8cea1c4c150835706d209e48cf8965235a1b548ce81b3035e0994460896320be1bc48d884790dbe30ec49b8c1e8dbf1c4c1ab836904f2467c4b291ad0daa) (ReplayFast.packedGroup 6 0x1a5c34c8c5722ca30da6f7cc1b000a0da40d8835703663fe41398c2b04ba224c62786d71bdd427e2b285369bdf1a1c0d881b30e0a2dc41ed801896eb00141b481b106ae06cc5ba8def183630cc3438ff904e630ac87688931fc6313c4ab86d70d821f3c8918c529bdf37bc852909f18dd437e00286890dae06c42e783650bba06cc22f80190d5600fc33286410a7e1cec3f98960a14b06c40d98ff9213e319c01091950d81427e86f90c69cc7124c1354def8b0a00141b481b106ae06cc3e087d50f9e1f246f78ff904e63f5c7318c8b1aae34cc85888930092379c65e831112cd3f5e6478d372162224c0248deb226a3302731c581103e398a189c31303353d6603990c7023a31da731c1b103663d643834def8b9e177469d8d771bde35ea5bac585000a0f3473187c10faa1f3c3e48b750b9e17746178c5318ae37be34285810e5e207c883853e96eb001473187d51bde3f5c7cd895716ea416a760c6ad0d6237aa5bac0051cc61f546f78fd71f36255c88587c90f9e1f041e685850b9e1774349869916ea14f476085d70bba363c6cb88350e5e251a5bac0051d822dd26f7c0230f921f3c3368883215a3e6c4ae83d52216162484f86931bdd427e856895d2216008c33688831f360f5428490a51102412c848909f16e942966f585811bcd427e35590ad12ba442c4418f9b1bdf19b46f75091809a0fda760c5850bae17740d984051d8215f46f58c8f21221afc6604ec18c823b02821cd530c82356a7ebc0230cda23dc1ea90d70a123f5c8638c6a9faf431c0d68c5f2266322a757c1b1035a00fc0b64e638cda06c40d68e630d7a09f44ab895d1f363f8c85690171836308c01484ad07aa435c615850918a600fc0b9c2ed02e5398e34986950d2e3abc4418fd7202e398a757cf9b1d5d405e01190c723253f5e6278ec1a18e321a757c6970d2a1a4c3368def189e398e3208c569bdf008c88683d307aa11c42848c0f981e379c3208dee981f1a142c090171bd52de636b906696eb365c2c08d9296cb19340fa4b5d82660212592c68710712bae34b87c90d7928160d881af0ace06724b0c81f06d20d5c47d870b125f084c139488d8d0e111441cc49307d1209e32583cb03ed13de3fd84f68da71b4c4a547eb903e1c1a27bc67d08a21b42150c7fb0da104a636b87eb0da102ae3af8540800b467c00d835706d209e42f085cf000a320c05584ab1ade0a846258035006646746958ce109ee04a403f87f71b4e11542298dc91b76144c50247f7823611dc4ee41299b161fdc65b81291b4e11dc2048b6c8fef362c08787f7104e102c4978dba904f04cc4ed47f79b1612cc6d344f7800a0d5c1b48279233e02ac6b782a1189600d48ce85cf0bc212ac64184f70fee32dc087890500fe10f44ee84771b4d1fde0d981af1f0e01fc08044f7800a467c1508c4b0066338401a8d2b233a0d5c1b48279015635bc641801b1bb212b427b88c120be1fdc6e4841f1b4e46c40948cb68fef00148cf82a1189600d4695835706d209e40558d6f1906006c8ce803319c2414c27bc4ad1cb623142898fe91b76075c1ebc92f1b4d0a86002835706d209e48cf80ab1ade320c00d8119054234ac01f8ce107ae372421384f70fee362c89a8dd90d661a5448c8d1b1b4e144c84f84391b751fde21381b3035e013403790ad0212257488582931bb113de002835706d209e48cf80ab1ade006c64182a11a5600fc1eb8dc9084e19b46708cb700921afc75a8883110242b46dd8f9b2096257429183d51b4e14248858dd909ee1af43e086470a2a362c1fb85490b65145621c890489ef1a5c34c8de11b1615947eb43d79ade0a841198d2a8543046425688c5215a0f5c6e482a11b160134207806e87af12b446290ad084e1afc4498cb7226a3762150c4ad118a3fa485690530d7e075c65b8eaf1b4d02ae641801b008600dc020919d1a56312c670811901560a841eb8dbb07ba341c27b8dc9218e106c85f8d8a89ef006c1ee8d07214a2d746c543dd809601aa1ebd0c705d61064215842f196e362c6d38eaf1b910a8664188831fc6080c0ff90ed0c7e19e415f8dc91a9e376c3fb83d71b760a8487d8d8a87af14bc8be808e8543106452640ab806e312c08c80431a560104670801b07be0f74055888311023f8c825820303fe43b431f8679057e37246a78ddb086a112c6c587f71b760cb43bb872f1bc102ae2038072800b467c1ab836904f217842e782a1000a145413180ab07ae00dc255882700fe20e45b28d6709ee358c8d2811b13b913de22a843d1ad613dc6af48278b9e00dc2f084ab0a2a00dc1318961026613aa27bc6750d32105c41343d781560d5c1b48279233e0a840028515188213dc4828c3707ae11f45b28c330cea01041328fe312ae22346238699082e1aea446c4710b9e177480c919b0a810f5e00282a1233e0d5c1b482790a2a02ac1eb84f7120a30dc6208263003622345b282651182224405791a3183d02be044810f015d22362f085cf079a102c2558b6c89ef467c150800506ae0da413c851507ae17842e7888d079a11f425584f6911b101c5b28c330cea111c2188c47186e1a64413ce6304c913de8cf82a1000a0d5c1b48279104e14521ebc26306ae0da413c85e10b9e0f5a055c35706d209e48cf82a1000a145413185e10b9e2de405583d7895246ac61d40ab800a))))) (q (q (q (ReplayFast.packedGroup 6 0x240c1e9867b19eb08cc68b4b8d911637bc35f91a9194d0bae0028b6713fa0a9c63f8c471ad6007408c82eb1a4e12b446290ad0cee1afc7294677880e103c4828d8685d7311c34482eb0cee012472946778d1209ac23886d70e0627f46b5806f11063e6c1e98677103e37425bac04d20ba0cb25b3c35706d22d4e1398af1836606c47e1419d8af2067419042eb836606c47fc8407120a0bac61b8c33188e102c35086d10ff63102175c40705d6103c2128d871b06148e35082a085d7101c6af8d6b08321a8436887fb1acd0a9e002836903620d5c0d98523054e0bac4af8ff904e627f24afc407120a1c4c2178427083633d2389cc37081a30ca175c005054e1b5c291840706d206c41ab83650bba06cc41186871ff209cc1758c1b185630ec12e802721da104c21488c1186e310444886ab1f0e45ac60f8565015e11c433283e50e121d5c39d42eb836606c429188231ff20a9c203842d083631dc85e80031afe43b47c388c5195642b417542a78a4606c40d98713054e3fe4411c823084e10b46b148239876107c61942a78e26148c0d681af1046306c6158c3b04ba43b4214811b1182310482f82a7077e192c0fb4823885e109c216841b1742358c6ce8c77217a000c6bf90ed118a42b485f83dd19f91c4e2918407000a1c4c411842f084e106c4af8c7b18ce31bc63980210d0e124c45c83e50dde317c297877f18b6322c024829092bf3ee4483c119003a17842eb85cf0bba34746af8d8f1b06097433790ed0d0e124c1f28695118223147f1852f20be42b44ab8d9305460f7435c87c304fe33e43c88d9690470d5c1b4871304e6148c203800506ca306c6278c2b04ba43b4460905f2362307c3778c37082e10346208c330d0e2234249804107ca308c2978c5305ee0b2c5b047138a46101c1b481b106be06cc7fc8713189e30cc2068c370dde307c14a828514d11c4e0d981b11ff2101c213841b18de357c00c86ef007e333408c801d1ae60da40d6835f052a328c0448049050a2bc41068b8d02962194441806a8a4706c40d98b750e26148c4838ff916a6007408c882312be2d9c34c804d00de220c44090ad1f36412c4ae90911fae15248d18f2f1ae619b41ea86bd0a124382797d10b140b130c651495f90461c4c5ba8523120e2d4c08c81b303623fe47978fd712be222c8d18a04a1633394685813903120bec1164fd79b7e442c6b34e638092012c657882b192d281600e86bf00de32bc0258a05192d2d9e0d981b11ff2363c6af91af2215208e5ba8523036606c44838ff916ce33d43898b53000a1a2441185150d5a19b436b801d0e4219046cb86971bde220c8568f9b12ba0f4c35e84710f861c0440f8d929bdf1afc1498ca6904700145ba87130a46241c5a98b67036606c47fc8cf50cda1ad46c186ab120a190486f8dc51a8e1a5c3e58823218d33d66b385151abd2d9e00286d70e262dd4291890716a6046400e81b303623fe43448699009a01bc4418881110a42b4447904b20be2574848854916ce359c67a866b1aee06cc0d786470fe2207c381870110ba094c23883bf015e0a7c7778ca299eb1a640d881af0d7a1f044b68d7b216a067467a4b678e262dd4291890716a6046400e8699009a01bc440904b21221524856895d11063e6c1f781b303623fe435a866d07aa0f4c35e850908e2438422f8b6696a731ec0028b531bdd27f63438e62920f148c3898b75000a241c00e811913fa456c79791231a453cbe21c8fb893fb1a6402689f500de348c856895d0d76416c333866b1a2634cc22284930a5e0f92483cc7b18ce19bc010890713fa2d4e0858f810efd241e28a8c87120e1a5408586bb1e2e3cba291c71316ea00145d0852318f62d4c6f78c670cde008479790ad12ba1aec349869722ca3f5a291c523036606c400c85e10b9e3fe425281ad214b2aec513820901522952291c71317422dd4858915b0a46429489145238e2642c48ad8b751a46000c2918d2f0d2a24646898433155d148e0018b751a461c4c5d090b122b6441c4418f9b0a46344c21989ff1f0e04d2858c1b3035e01348588003096212cc6978bfb1935456e35a85e10bae173c2ee8d1d2162224c024804b1b1e329c67c8967061e0902899cd5f13ea344a891d0b1112601246df9135195d441e00e86bf00de012c5029135192d429612e90ed21622304024804b20be0a8c13f8a052352325a797c06f00963cba6f7cb53036206cc3448ff9003231bc00d803f18be37bc1ee8f2f940a318a6f7c883215a3e6c4ae91272216416c6458c870d2e1b5c647872f20cd2d4e0d881b318e627f434c804d1ff231bc0118b5320b52e8608e811918ed27f66338c7313eb013479749079f0210e41b4835706be0d9414a877f13ce1acc116840310561594190822f067209cc4fa829713b51dfe089811918b51c4e389877f189e1a546f78c3316ea310460d8907123230ea483c4392346313c1b4835f183e0a541428ba08e271dfc6278b75188230dc2618c1f0e2606b40d7812b0dbd1c4e61b8713189d1dfe0028def18662dd46208c1b0efe30ec85289188eff1b5c0d981af0a2a30dc34c86a918ae1dfc4fe8109183e014448349fd920e01441498c1e920f06c40d790b507ee309c2a4819c8eff00a43368907121a3e6c7f1895d07a643b44fe84711856314c344877e8d531aa432050a58d26) (q (ReplayFast.packedGroup 6 0x31cc6af8ff91a3a097417e83010a46363a180c1b3035e46c41518eef194d0bf600e88cb11a2223c85691b2816301b4058819d833a31ca12ac4b1190d06762588c87096644d462d40b1854e02ac036809b000a17841b483570b9e007412a81fd033a09cc05884a51abe3d2c2588d72816302c412a835706d207f41398a4f036206cc00c835706d207f4139801d01562e8403681ad00820f6c1f189db15d22dbc09a82fd19a2054c03988bf03fd0bf600e81b3035e0134258806f11063f8c0ff810902a6339410e896684ab02ac153806d013600142f0836906ae175c2e785dd04c209cc68e867d09620952130c0ab054e01b4119809a8163097412980ab000a0a9c036809b0cfa02c4258823304ab34bc0ebc6d71e961c0c82486a103620d942ee81b320ce00641ed81d70da102c612e8cf4813717840d881ad0b9e06cc63f8c471b46361c00e8ba1082a0134058825504ba349c7fc84a508ba35ac57f809b003200fc66e8fe1029b3e6c432814d07a1095663f8c471b46361c5d080b1009a105400e81b3035e12c40378dcd1106223c0578bfb196502c60268415003a06c40d981af08ee35ac7fc8d2704ba01bc442905f09664514659406d81560a9c002836903620d5c0d980190036258463f8c471b462e8403686871ff201041398d2719ba0974058825504c236dc7ac8883110a3f8c82f863f0546352c13f83c705f60c3c1888d031baa15448ba42618866293212ac471036606c400c804119ba3fe4693835706ca101c21584d908060f946db852f0b3a374417b82cb16bd02c663f81b303623fe4693825d0032010466e8ba11b46006c12a842b1b6e42fc681804b07ba0a444418dd1111e3f8c29780b103fe054c528425598fe06cc0d88ff91a4e097400c804119ba2e8400d81af04aa340c7ac88831fc618fc7cc8d4a84ab1acc4e083dd05f62214116905f228501b615380ab12c2368c4338dcd188e2e8460a8c7f036606c400c801b0d66069c6b5842108ee0674693803f19ba24dc130825513be340c02589c100da220c7cd822f07a2352c28b850d096a12bc18082fd1141277e0d981b10032006c63f8da3033a349c01f8cdd08ee10843598f5911063e6c4c990031b6d2706025813900da2204138902e926f0a9c4b08c7f188e02ac6d18d6b08ee06cc0d88019003606746938af10bc2173c2528a4e90cf02ac1538961188e368c63f81b30362006400d80050bc2173c43384a51ad6067469386d70d1224da0cec4210339219e00286d7054e258463f81b303620064055836906ae1a1c7fc82731a4e0974382804119ba311c5d08c7f003606b423883db07c63e1c09a8cb313be27040248089015e05344334c8b8ea21cea4b0c23720a6394c7e9843f0bc202ac2e78ff3094a06cc0d88019003600142ee8d9718de31ec80b88831f36435c64587ef103e258441d81690a7d365e7298ff30156365c6b1901711063f8c25682330005365e0558e531fa610fc2f085cf1fe612940d981b10032006c00281ad1b2e34ec7ac88831fc642941b4835704e6344c3838fe5103e35da6cbc36906ae11dc6cb823304e6348c12e8b769b2f11dc6cb800506d20d5c119827316ee1c1c12e881f1a1e1f4c6994e539fa610fc2f080ab0b9e3fcc252800506d20d5c60d8c3b186630bc62084771b2e1f4c6298233103e37be13987069b2f1b3c5fe493784121c12175c04119a9075e3a887e50e7506762568f8d03ad02ae15380ab18fe311c0ce82eb036206cc3598019008200fc6b58d27095a23148568937234632ca49bd1510d7d0bae15380ab188e06747dc8cdd0b9e177421c84310a7e31fc20384311ad610e46db8513023200740398883110e3e6c7e491271ba206cc0d88019087236dc20380050d6610142a485970f8225820cec2a701560bac1b4835f1b0e067449b4b539f32340a49bc2a701560bac6e681b3035e130c49b8cb281570d5c1b48b5301551fae6378c7318f6443487a8c8b0fbe323a270c01d004631ba055c2eb06d20d7c055819da3460a52055c7eb000a02ac33e8fd50362175c1af83650bba06bc3538237045a1b443f287fb033902ae00280ab0bc213842718cfc93d327a44fbc9f713c30a5c4f04cfd835a06bc0fa47eb846e08cc3f54bd19b26379c2618cbc8fd700142e783570fd606cc0d88019015606b41b285dd008a0bc467e845117a133f61ab83650fd60bc400280ab036606c433e8705003201142e7865f035a177436887fb17a314f40b748b998d634fc69d8d0f009a19ec32147eb8fd600123bdcc8f1af612b469b46539ece2f42055c67d0b9e1774249844711720f9438287070cbe194c055877a96cf130c7ea8c369123138c7c0477f866e0bca175c00516ce27f4175867d04d611c4119877f183630ac619825d095a009c4608891015e44d460f477f800a19f41198fd50d4227f44c0877f080e1b443fd8b8d971a10642078d66971b357c2128d829303008400e8c668eff06cc0d780050cfa09ac67e84e3020208cc23889fd171a01343bf8d1318de046412e806f1946220c44780ae8eff2e3402680050cfa09ac119847113fa17840d981af19fa114427084e30d9e04043bf806f110622047cd904b07a60f44327867b0a12424469185490b12260267ec0050dae19f438186a10da220fc38e4b8d800a19f413584711faa27f46af8c73171a) (ReplayFast.packedGroup 6 0x362c625841b083237246dd906f220243bc6418ce11bb600740868233052234aa1ebc12f0e26369c0d783d71896017c0318cb71a0e223c0988c83003a1afc0448883146e011c111821f10ca05e40768b92911f04bc0318d0700be32dc1eb8c4b029a35bc02387131b4e06bc3fb8c83003a043435f8089139e220c111886502f227ba1ebc059025d053609780591896008c02f8cb70226019c6c5814d008e00341b48357035a06cc03788831f363f8c1eb864f0d320f4c6e48471046634ac13a820301b646721ebc12f00ce362c02f8cb7029a016462581130046011c03788812096018c68383cd0e26369c2f085cf060636ec32484ef09ce04c4255414d829a312c2078d8b025e0034450414d825e016c6c5840b1b761c4c1eb412f800a1c4c6d38131025e37243898da70fee35bc336814d1b1624146ec919f003600c46258427111e0f4c23884ea911f1c4c6d387f71ade3e6c4ab910a8fef00f424a9072829b04bc6e487131b4e13ac24a8d6f081a1c4c6d384eb092a35bc238812f1b92053471c8c4a829b19b4011814d07a513ae1b48357035a06cc06a80d9007609d20a6c023009a240c445806f02263e0465b412f8e26369c0d881ad036606bc7ea812f1b16312c026800520de35bc207802302623e0465b84eb08e2044c0378019138a273c441803901d2053467046e18e26369c8378d6f0cf6008c0d681b301a6036401c847119c23fd4370840f1b76236c6c5412f86d20d5c0d681b3047a01b413a812f0062034a389c7f719061c4c01e888f1b1622860d881b300ce0062447c8cb111d209e1888eac8e271c4c6958d6f0cf600bc26685cf0bc2128c4658cb70fee320c0d681b31142042c4b28c4b0842012403789611106094c7cd80db007233840e386e11a9e36ec0d681af104d25961b48357035a06cc018827501b5228626685cf0bc2128c6b788cb196e1c4c69587f71906228483982530062312c08a84210092258633d802f126f419410148cb8e261fdc64184cd06d20d5c13a8123114317840d685cf03660364069803d0945223e2598cb68e27223c02f80670e2632da447c7f71906222601d919e8fef02643fb8867996e20e602f806c8fef026403680670e2712cc6c546df8c420742084c05f0211148e2fc83831035145e7a183c28a1b11f4267c4b70966363a257c5f9103511f62f085d70b9e17746558cbb0962329a180c1b91162264440d42fd80e63c5c8af415780da055c175c05f183d04a633e83650bba1a84094400b804a002a0abc06d02ae019c61b4157895e0c041428c4f0d5a09fc1758c4107de306c044809b00da00341b4835706ca0bf41178233188e055c347888d088a0fac87782790a620bcc10d415787de30cc389815685fb1ab40368063184e306c023800d0bc20da41ab85cf06ca09cc615825d004e133c611850d185e0904880845118661fd417e8c5305e2312c25582c708fa2d6a286c1b1035a08dc0b68c470a1214c43898e5b1865133e013825d0272217c45e90ed0c7e311c25ac237185d0c0618084c3189e1ab460d836906ae446c13c8c4b04c62912257c4b318750bae0368063184e153c2c285d70bba0fbc2bd8c1b06d20d5c0d782eb04fe0a146278fcb04f2312c13180ed16510bae1758301843e01b2175c06d00c6309c2a785850bae17741f7857b174d055e88d89651895026e04d8157021e044c60d415780da055c02f8c5a84ab06b40d786de82af026c08581ad035e046c08c8b651875026e02c806d813601b40ab808304a90986017867b054e12b20abc09b00da055c03e8255835a06bc5b2415780da2d7404d40ab8d0e00dc2248838813701b40ab809b18ee17842e784a506d206c41ab81b3046a08c413982550032000c6a18357035a0d94019807d19aa0bbc52782c515ce028c4ec409b8bc2173c0368157094a0da40d88357035a06cc130811b047208c4139801900fa020405582eb083e026c4d242eb9ad6349c12e87f6854f3e341e9426180da055c637835706ca08e411a823118fe31ac633841f233e00cc0408c5f05de0b145dc425598ee0974001409b813631ba0ebc5e10bae173c2ee8c7304ba34720cec6d72209055e0d881b3006e0062058c4b3194502ae4fd89c50152276a04dc25d1a2501b605580b1187601b46bf804d095e2e8463b82a7013606c40d982610006097411b8d4302ae0064026819d0082103c6b141579a8633540ab863e833b09740378643110619ec7f18d630c7e0baa058c0b1054e02ac036809b000a075c12a8477033909566af84b1096635cc65186d70d420a4c39041d78162075c25784cf01562e8423882a700da026c00285e106d206c41ab85d70b9e17740d98ff904e63d2c12a84b51a3a363c12e830111a242b47ac44b58bc2175c2e785dd036606bc02684b1096634bc65d825d021201bc13f888884ab095463944af836206cc4c08ff909c1075e0588471054e02ac036809b000a0da40d883570366306c61b847718663fe41398f4b085502c600282a7015601b404d85e10362173c0d980b103ae30ac7fc84a5095e2bc47a541d78162075a257c42b186d075e0368c3703ae10ae2588c4e83af0d5c1b481fd04e6001415380ab00da026c33e81d687cb207c62942fd8cfa148a058c005054e02ac036809b0cfa17840d885d70b9e17740d98ba10162101c20a8421235a))) (q (ReplayFast.packedGroup 6 0x27d4413803d007644ca413c71f035a06cc35f80d501b6049413780028e3f126c2508d628e2700140d881b30036008c01086e107ae130c77686be87af17840d685d70b9e17740d98d1d07ae357a370c1ad036635cc1eb8d2e8d7f06b40d98ca307ae326a27ac1251f010f5e25081d784de036a0e0c4a108b905ce036805f07ae07040eb81731b0d133e27a84c186ca177440f873a82e70014036800d0e2605ca189c8f5043e279a0b9cc73194e00146c784cf1afe0c4c203842702e6357a189c0050d7e42b44ae86c12216357c446822f1b061f5469f41d7800a07041eb806d008e003404d81d708361a6403184c1003a01bc4418881215a3e6c825895d0e3e325c1818caf062611f465c888d1e5d0c4e0238063192e42d46608699000a1a2438686d70dc2419c189878e8e3f01b403180050966130c3708d0b0e271b5c35685368dc31a6402383f70a92001485a83031d821b8438f87131b7e19046e2471f9d821a640028d631b5636cc36b90cb1b5e25444138d428e273b040068005111a35cc3208d7a8dc33b0434c80050cda0f4c1ea84710a121b8411790428dc33b040028951181d130634c841b000a069c6088c5b18c601cc44188811f36412c1fb8303097613042598c7b18ee22342708ddf18dd17be33683d283af01b40eb80631a05075e6598c7f00da026c0eb44f58dae20d438f41d7800a003427a84c31b9a1ab402381d68a6f087c39041d7800a00740378881209642d43208dd483830f5c0368047013600144c0853700de220c7f181d7043e07020ebcd8703ae404c68b41c180da089c04d85ef038227d421d45ef80da089c031809b008e260400283d70a6e01bc440904b11063f8c6938c7f1966340c2568643098642d46b586791b9a37542cbc9851ba114de835806d001a14dc20d84f589ea10546d14537880e361c639842d084e10bc6bf8d5f13fa241a27ac41b0832103c6db888d1ad510ee64d84c31a5d0f5e033806c862719ac3978cbc8383446c002417389263faa0a6c6871a4610bc2f081b10bae173c2ee81b30082228400c8d1d00c61a64677854f0606242c7e4814d20c20fb42498460829b142429d85970f9e34ca097c86f2291039e24d9072813f0034018806c800b04bc3898da7000a312c21e8d8b08aa372434c84531b7605346b781731a5619ec20381b1035e027c47c8f9b2096255c1818aeb2136341c6f087d500ae0c4c6a7409f825e1c4c6d380051896114c6dd814d1ade05cc695867b005e101c0d881ad07aa43242848ce1006605b2002c14d1ade05cc695867b005e04bc20387131b4e305c0d380051b160134073810b0382220c44090ad1f363f8c825895d07aa0f4c2f783d70b0a11446e4869921360fdc4b082050c2e119c27a874711ce1714490809f0a36053c43243d7829a35bc0b98d2b0cf600bc09784070382220c7cd83d50a1222048258fe3000a362c0348dbb08be44341968ddb1bc219fc3ef872f1cd21dda0e0c0e7021600146c5804d029a35bc0b98d2b005e04bc203806e81cf06b40d780e71b7607d438986491b4d039e0028d8b009a05346b781731a5600bc09784070bae17742c281c11a0e15ec038812f00d200140a6858508be362c6b78407110622047cd904b221a0cb41818ddb1bc21a7407388351bb107060978069000a05342c2845f1b1601346b781731a5600bc20381c116ea01bc4b08de11106094c0318f9b0dc201b20e0c1c1196e01747c041c1821a320c0028d8b009a05346b781731a5619ec017812f080e1dd467090c9038a2382002c14d1ade05cc695802f025e101c002807107ae33840b98d2b025e05346b7867b005e101c0d688831f363f8c0e0400587ae338402388a1007200121ebc1731a561c4c6d3812f0876372421c8dbb029a35bc33d802f080e432475a8903008e01244458cb7233201ca0b9c173001a00ec00242ff8f961af20b9c1730466372211dc7cd1cb105ce0a6812f0e26369c2e785dd02e6312c229823b0a7a3abc3898da7025e05cc62584531b7605346b7843d1b161a643368407036206cc670802d219223e482583031a0e015c00c423b825e1c4c6d38173189610f46c5869908a636ec0a68d6f0476353c3ea82ff04fa338217fc1b1035a0bb40b54173829a35bc336812f080e1c4c6d381b1035a06cc01182ff1b1610e400c8dbb008e3ad4670807111063e6c1ea910d0a1205cc6ed42ff809a1a640a68d6f0cda04bc20382ff01320f5c35f8881215a130c825895d1bb2424435e85490f8200140318d0712da42d400443d78132219a17fc12f0e26369c0d681b319060bfc65b812501aa017c44842ff829a35bc09784070e26305c0d38113009a008c03788831102130425d8f9b20961714848414d8e26369c0a68c8302621fda0a6c7131b4e04bc2248c4b088a36ec0a68d2b036606c47fc801d0862362c02684471b921a6420380711102412c18180631a0d05363898da7025e1124625801d029a338402087131b4e04bc2248c4b003a053467084471b9219bc2188d8b088a36ec20381ad07ae376c49a895712d63f8c68382ff04090f5e0a68ce1036206b429d816c829b1c4c6d3812f0892312c2238dc90cde10c46c5804d0d3211146dd840711c2251444087cf0faa1f248258ddb1a9e378484885490a6d04be1eb814d1ade04bc02387131b4e017c0338059196e) (q (ReplayFast.packedGroup 6 0xf1c415854905f644bc681414d829a05cc0a78d6b035e069c4508067007200ec66e8d270cf60c3c0e382a51a96012c5a9430f8216044c7c08cb2854b05340b9814f1ad6069c450803b1a4e19ec01c8cdd0046001403781c71106352c7cd8fe307aa449c86482050a1237446db8291857e1fe489041a7800a06b40d98d87034e349c137803b01b6034c24d8da3024612cc65941a7809a053c6b581af034e003401c8cdd0522042c089906d19650a4633d804d004600140d7806f038e220c4408d4b1f363f8c82583d5224e432410285091ba236dc15f86850ff21ddc3978dd5216a2d4a0d3c14f1ad619ec0118005035a06cc0d3806f12c2220c1298f9b2172036a0d3c10b023a039c6d1414f800a06c40d681b3007a128406d907304a609bc0858d270042228400c8d87008e017c031806f1966340c44188811fc6412c10184c3216a19e46e68dd51d82165a0a6c14d034e053c0a68173054a0f5c03380050e3e228489a803d007200ec6518ccd1a260124089806f11060a447f1830f1aed0f5e0b9814d054a019c450803d007200ec1ee810b02263e0465143398d0e41da152c14f029a05cc450803b054a0f5c085806700d20da40d6835f035e3e0414a83c704820ce40f943d7914200ec01c8067226a0f5c27a8713822632aa27ac10b000a06b424d851501b2094c0898c9b1fa232ba1ebc11319250a960b9814d114200e435980670cda053c0028e57054a33548858ce50a2a3364575864119d50a960a688a102e600ec72b8067029e0014039888311023e6c7f182711012449c47b82a50dae0f5c0018daf20261a1487b43d7800a14546918dc1061f404c342825304d50a9603388a1007600e4034836906be0a9414a83c704820c3c1eb44b982a6287a1ebc6b307ae019c1e6910b1fae36ac85884390a92100a152c0df22160a921ebc0491cc632aa152c5e10bae173c2ee8cbb09ea36aa0a7c14d02e60f5c25c800d007a00e401d811d029e44d41ee866d1cae442c82d86c11a5e339434b87c1038e37ac6a98311210a09fc38988fd1206417c43982a5040a0efc7ed4713a216449c47b8de7213e3f5a1eec1af1a2633343378d730d2a1aec4ab895d1fc642b481b83dd2181053e01e811d007600e4002814f1a263334651866f009201bc44190ad1fc6257410286bb05961a5c34a8d771af61c4c6b9414f823a00ec01c814f035e240c7cd888b12ae01bc82d804900961a5c64b8cc1063e428a0a7c14f110601ca0a7ce571fc619b41ea8509000a416c36086970f82053c6638ceb040a0afc3a38ce70d0a1ef20a7d05b0d2e442c33683d50a12001489388f70fee053c0028dc10b0237123fbcd2f1a6e34cc389c6d70e5e1a14833414f9fc614243368005040a071c0a9814f0e26355c2c08d5a8e271c4c660909f19791c4e0d681af142a01240748864897f048c0d7906c897322840a643d7829a069e00d88a0829b05cc0348005035a06cc25c81a70036008c010801f07ae0534266811d097e1284899826f01a6171609180b0897f06b40d980db04de344c66386870a160fb42988460829b01a400281ad03661c7c06d826f00ea344c663888d0299069e0348005035a06cc2e28713034e042c06a80e701a62024129826f120612fc03a41a78e26171400287f7009a01bc4418f9b034e202623885ef0e3d069e026806f11063f8c7cd80050dae026403481ad0b9e17740d980db04a609bc80981a70006344c356868707da2234380814d205a15023fbc005035a06cc6bf849b01ce049406d8ca704a609bc0248d1700de22fc80947138b8a0474389888300de011c02686e180921b840918ca68e27047404c80050bc206b42eb85cf0bba06cc7cd8fe30fee1c4c820847101b6094c1379013034e34723fbc11d099a01a400285e1035a175c2e785dd03661a1c250850b07da036c230852f04a609bc8098d1d1a66013434c866b1d0a01ba389c005035a06cc8998d5f03fa09bc06986bf824612cc35f45c5800a1b5c006803d00761fdc2e2847101861c4c7cd85ef1abe1c7c689811d13e91fde01d803d001a026403485e10bae173c2ee825301821c4c7cd8fe32026347468981a70226047464d91a300e91c4e86886e1836606bc0268049194e0a4c07f45c5807600e401e8099035a06bc06c810b0b8a220c037804d0096357c6688d1719f219b40e38f991a7d17160028fe30b8a3334689866f040a1c1416586851aed17167cd8005034e33448938d930d0a1c120d3c66d034e013434c806f110242b4825895d07ee1714404880b129512fe4399012897305cc370810b000a17842eb85cf0bba044c08e8713097232ec6d580e7001a3e0225cc699000a06b425c871f20e6036400d803d0076094c689866f1cc912e634c804d0132069c0d78023221619b44ab89551f36412c1e983f708e212fc25c90731bbe00348368c128e2700140d68d8f1afe126c07387f701b2006c01d8d5f04a6345c8858fed20251b860b987130dc2363c34a882710cf395c8854827800a06c40d98d5f007a00641eb804713151b8604c8005034e06b40d9804d0d3201bc4418881215a3e6c7f1904b12ba0fdc4138c1910ce17146b986e10942404c30bc25301b5171630b86990cda1e3c2e283d290cf306430b86990132069c01e803b1ae634bc3368ff50f1e171623385c4904f001426184b12216) (ReplayFast.packedGroup 6 0x255c88586bb189e1a5c36b90670e5e315a11bcf9b1fc6410403a847104a60362094c00500d602c42038121086630cc21f8c470cda228400d81570072308c01d8c2b029a314c0948c4f0d2a442c68d89570a123f8c81b8205052230ba094c06b02ae048405888a1018606c403390a1000a101c2198c33087e311c336801b0072308c01d8c2b029a314c342826a816302c40358157000a142c0908129188e09544114129854a2282058c06b02ae04840028237188e02c460f815704aa30ec09484b7189d08de035800502ae142c6198121114219b4006823712ae442c35d8c4f0d2e45ac2b28c56824301ac0908157050a09560988254850b04840358c3703af075c61d42379fc63e6c33681ad003600e401d83d5184630ac25c820483af01ac0ab81d709660baa0ebc4b3097e307a090c12100b2071e18e806c8243048404fc09f00b2467a092c02f09810486090806b000a055c61b8c47038e117461d803d094241cc2598124838f1a640358157080e1114073cc3301ce06ce035813102ad053689382cb1cb9039e3368005093606b407380d9003600e401d8253184630ac03a8e5b118a3f8c28c8fe912ae314c35e86850f82207c0d941258246307a090c06b024a115c2258c3308a230ec61b8157080e001411982370ff60534090842b0e5e1e4c2cf8580824330bc615802f0cf60db42f081b106ae175c1b285dd05e2314c7f288c51fd20f5489385090242308a0a6c23708ae01ac62b869f08ae01ac2258c33000a08cc615802f0cf61a9c203867d185e1fec0a6881f0366240c439807507ba094c61185331d7906ce017867b1fea0f54238850920a105366178c5718560d942ee8c530e761cac7f288bd0da61992092c0050cfa1a9c1504075805e19ec101406b800a053403a831300d6049435384070cfa0a82092cb8d061e46b2058c061097d01d60a688a10bae01d42e785e10bba0014035814d03ae0c3c6af812518e602c404d806d008e01bc4418fe3095a08cc68e4125800a06b40d9849b01ce049406d810b194e09bc02481c71a2d075e03a814d00d606bc0eb83131afe04741198d170042100c6c782851abe071c023804909ea329a142c005036206b40d984a10032036c023805f04a601bc6538885050a42ea201c31300ea001403581d70466345c353814d0cfa1b5c21d8d5f094219942018700887735fc08e81c7008e1b820e3c02100de220c7cd81ad036625840e38ff48627053445041d7829a22840a6807500da0c4c00281d700d50c4e4508d7e83af133c02f850c80eb05340358005009a01d400e801f0162075c04d84e118be31dc8808c7b00e6220482590f5191e1a8c2588641190d075e002806b029a01d405880210046075c0018d1309421afc83941d7800a053403a8023035a06cc13780db01a612842e2871e8163008401181ad03660c3c2708d130936075a03ac04d029a01ac00281ad03660c4c03a80b1061e126c073812501b6042c129826f0876258433b40b180ea0c4c1f780b108fa14342618daa816306bc02f84f480eb0c4c002806b0cfa1b5c35084f70e021c0c24d825304de01d400284a109361a8436b804d0e420a4c29b89610162358a29bc11d0e2501d6034807509661c841498c9a89ef01ac00286d70cfa419c201c6a108050c4e002806b0626133e35086d70a6e01b2189c313009a026c036806b1072018c267864f0d3a321c32182330875133e026806f1102412c2f085d70b9e17741fb84cf1976342c259854f1b5611446df44cf8962130c6558c9708a2153c657431380da01ac0348005099e13dc02f83ef013601b40d78135062611f227bc00500d6133c04d814d0cfa0c3c41c86a7009a01bc440904b046610ec4418fe31f360fbc368823711723f945e887f50fbe1fac3bd84ad16ea359a267c67d0dae1a8433286d10e3a0d942ee8795201a1cea260c3d31f1a080a187c4471649071e2388616829b0034036803b007200f400d806b000a0534260830f099e08dc0e3804d0b2e18fc33b84f7087519de5028d728c7f0034036803919ca130c64945979aa6130c64f44f787ba42bc46241c79abe334468b8ca71a7e19ec08981c689eb048c83644cf801a12fc036430f8d4e0034036803d171a13dc18744c180d61a9c006806d000a19f436b906702e6100e32084c0861f0c3c20784211afd0c3e6af84151ac5069e33e86d70cca133c0b9c701019e1c0a0a6c06b001a3f540a6806b001a01b401d8039007a05cc187811d046e069a187c06b001a01b401d814d02e600f400d830f046e100c03988831f363f8c27a8d3b2166343a27ac00d00da00f401c803b06ae0d9417785dd0b9e14fc00d800509ea344c89389931a6611c43f7881f107513d600283dd0c7e3f941298ebd1aed100e6b38d231a8e19ec0e343dd8cf638b21ebc9a902a62682187c14d001a01b401d8039198e00f4666867b19aa006c0358005035a01cc4418f9b1fc63fd4101847104a63d2c06c800d00da00e46728123096e324a152c00d1fa5069e6b18cd50006350c74b8d9c82e70034869414d801a414c035c00502e60534203850b00d6106c2138d5f114200347dc406b829a05cc00284070a1635ac2108da300d6053e09880e680d710946db84211b46103c6c38023080e0da41af800d00720c3c33b8cdd0dde32cc14a804900d6220413886b30806)))) (q (q (ReplayFast.packedGroup 6 0x31be3c1863e98d70e0c7a84c678a021e5c3aa896498c7203c4294c5f881a385a45cc057117130ee04c8c3a96ab0e0c2fc8b54903b264440e4c5b8e0241e262bc0570335314e351883c8f47180c3d14c4f86de177c04b4c4b801e03fa283c5070bc52d9630d83a908fa05fc5b24c47874e3d22620c2d906dd30ee43d82a4986f015c0d04c33806209ca187c215061d30be00881a0985701648424775805e1dd2613c03305e92ee61dd8bb898471bdc3324c1f87723d4a60dc0cb04e530663d28c17832e0c82439c60310e51e2e2fa847910351ade3c4878b12961ada5fdc2b115fe23344088bfa982b092c13a49858c560ef44c24c13856604f41774c1186ee2062607c7b110792fee46688130f1d1dee1c5877b05dd2f46103827697731c6c38c8934974f1d9410782f497431c6c5c9c6b1111d262e40f82f2930b262c4c2888e971b207c17a4b7586ea09aa5b7c61d1d292d9e411899e96cb3cfc0e74801897220040e74b5f8b9217642554af1873e2bc25add1131f821b7a5aac81b1ee60a925a9c6e51d7d2ca62e39070964b204c125836e95ff0e2c10a876505e12406310890095e3261c4c88ae988ae208a3d7c0d10f5d2b9e04c900485530aa488c4a7d874a074251bcf45103528160d882b31ea528062fc838313c206e24fec6c90eca200a4b5c0fd12d527ee3d8832093df058c8a7480b81c20e9440549e780be040a4f0cf730ca1277e0e180d1226d276e25a88b493b31dc417949cf82ba058c00c49c58e7a1f624e0c38d211526a61c5836305b209ca4c9c16703f5262e3c88fbb00be08da4c2d11f1f76018c0ee498186c60d54178496b81f600624b3c4610926117a4b2c2b50e7504be097858092c312ac22284a892bf0e2c0b38603039209bc17a42838f3a0a0a4a2c2b3003124d67a982b50cc91ef62ff83d90f7a14f23d7c60703911ea63d787a884a311a423582509243203c80d85e30d5e1cd42b587ba92333d541b7490b8076425a483c2b506dd240607081d091fb1dec17b48f980c63eea47bd08111ee018423048f780aa420247ac03d07d9236e00b81a091971cd433248c5893613b245cc055046d22de231845900b61012448c0e30c3e074216ac2d506dd223e31583bd107921ce0b381c890df1c6c332486585aa09ea3d4c7a90cc920e61258fdc8f2716b43c9482787323d82411c87d0785202e30d81d090130e740e847f98722034413c47f78e323f723f5c39101a23da23efc17f0c36073a3dec5d909451e8e1c5816701a207223cdc20f04811e562fc913c8f270f642a1478f845619923bfc20f0cc91dee1b1827a8e3f0b6413d47178f321e8c33245af856216ba389c20704811bbe12382748dc31fc448046d3900e407a0d9c40d036502c63f880b08d7f1064894415b805a056a33cc67b1efd189620986248cef1a643c74647883e2462321c0411dbd12fe3b384be8c830a6c4f0448389a2120a31fc6211d39185e1c58f268be300bc72d45e18b2629f227bc37f09ed12e631084b888fb0e8c23e42a587060a922e2c02f1fe9165e2f890f08b1310948864581805a449a29bc0532169149e77387c30f961f2477241d78d12075a0d2c2dd0349053e345814e889f113c74f451380864262286c1770af913de2fb918e89c317dc1e18f5f231d133e7f5850b04e513060b281c8897f0ac40b3877e89730ea441844b5870617e44558f4503723c3c32844ad82ee280223ec61916a9115e3108f411e7a073c182883084d717dc135443b8c2618da215c38b035a031446685cd0391100e30785ed0c6d0f9663e8c7b0bc50f7645b81ce8017022400543c18c2a201c31c901f127a1c347a0908301be07421b6c63706bf4074418435386c60d4c19cc20704e90c4e14a808d1dd90c3e1c58e2b05e10bae1bb8e06854b17e40dd42a180be4212148c0410a4e4182142c62f03f109ae05181ba84ab1e6c1e04237877a34820ebc03b04de086a0e3c48b093a178a0d9c0230cda1a640388945110622047cd904b07aa162484841a78246430a0d2c13f093d055e7cd8fe30e2d053e0208ed2829b015c7fe40e78d0a4142058c81f0c8e214a04fc3d908c501ae02e81a4800b02c4035809f1882039c61d814d02ae00140a78c37201e30cc20e88a1046600e46158c231d2e12d20a7c09f00d6039c0eb414d813e01ac0738c3b029a307c0a784b3186d053e058806b013e039c4508157001a00f42318fb881cf0534058806b013e31040ab800506d206b41af849b038e069c14a8237188e039c61b88a10672006c01c803b1866257c0d98c231856036428982531cb5039e035809f046e311c00280b11882055c20b8699029e00f40734237800a05341b4835f034e0a5436b81c700d6027c0ab849b0162310433e823320de3f547a58701185630cc61b8253005e102c72d851107c9069e0e3814d00d6027c0ab8005046e1a9c12a81a7029d095660f8b67189d08de035809f029a307c0588c4102ae00146238237189e1a542618c3711420ce401c8c331846108c74742379f9600120e3c09f00d6055c002800d029d053602f806b013e055c0d7906d00d6027c0918156824b016404241218cf60492058c0b10242016c22081c68253032438040b1824201ac00281ad02ae02c42038439087e10cc61d8c47186619b4450801b007200ec6118c2b029a314c3428129046e) (q (ReplayFast.packedGroup 6 0x26ba4a9c4ff12a513861bf84e0a08705b417a501f86ea06ea785d01f1dfe103c785502f881a386280fc41b084e3bca80bccd92111403e2c589b49ddf0e344e789451ddd061688881849c8f097c12e8e469ffb136c26e8aa88d0719fc34182f097ab179c8bf49998bd6179c5ea430d93320c324fcca9d0b0e2a7a4f6cac90b0e2b424f2c9e513da0a5c4fc4ff787560eb41e34b098bda17a42f38b08938745fc4e14ff5871e4604392436d8c260db27f9c7f105e9141e15985069fd71fcc17b450786ce0ad42834fe9871a25144e782f2839b185443f81cc9fc3164c4dd4045841a011206dcd4301b53f6e061801892a70acc4a94fd78c2a44fc0e64e3d8ede0bc2585c5eb0bda17a458540ff801e003407f452b9c7a26ea290c52b0a4132ae3ad8caa962717ac2f685e7162520f61a8883c9fa33c14788841b1c3923d634388f49f833ec40e74fb98c2a44fc0e74f998f5220f2567c59114450b7e567858d0b222b0a16ac2df05a93ae640782b11d712b3e5678587158d3e3631781fa967f17ac2f48b3e9f0b0e340d68f81928a0dba7bfc8eb0c713dc608981171c393d9e33086590ee13d6651f859114753d4617583771ec13d0e30a839d1e5f18e47d881d09e4f007408c88609e2f145c0e84bf98bd617a42f38bf89e1f03140fc4eef839200642e481469ddb2a742c88aa29dcf18541ce91408bc31784567858b156132f6179872f13b332f44ec4ee591d616ea738c29d1489351e7388e0d021a390246dc01311b52d6e79e8f41048e0ecc5ad47538ea6351a756c1af1d5a0772715c0630af512be1c188ab1e8a0a9425780991c550b4639e82d09dbf1a343b94ed38fc60c5a75ac071117e080a625c05518960212756c31906dd01ae75a806a974f0d0c5d34c1b8412306a18cc3191d593b0601890749b3b003c6ce4ebd801e00340804eb5802e005407f48cb9196178a756c1431d3f1cdc15e44d38c3a039426947af87221eba260c6030722032c2604901874e240274ec6292199361e1d98d869a970aac6a54e95807e09ca747ce690ef13a161bb881a9cd711d45ef4e698f2e14042bc44d38e2a134a731c6590d1232da72ec5830b610b460a482d0941b22d446a82d091b3003c506430b85560e646b388d9061537ae1048dea9cb70e4c1b74d6f9ade3d4271bc5ff095638dc2544d4b86f6352c6b54e59812a11ba729c017002a040a6d7c79d1b5d38de1ec84ee9c5b17fc2f1848d0a8938ae37282768e671ccc3b94deb819e09ca6f3cd5f11dd378639c85030579360e1d683871b05377e3c28cb296cf0e7c5b34ddb8a0a1cea6ecc7e71bb10c2615583089bb31fc439d4dd5933e20ca6e8cfed0d710c2619283089b9b204415d836e9b93005c06a4dab9e823cf45ad4777802241d204fc6cf0b5a027a138c3711b55062e1058776830f09c40c58007030d37163af81809b273d4432881491b2537066b58f730b2d267e1c18997133e208e6ab882289a7119c26984c89a97054c6a54dbf8412033c13b4dbb820607726dbc03101a936ce15b83209b5f16848664dab873e369e19583c284b7096c88c4da38e5e1eda607c3b7181d36760068102992f0ed464b4d978e5e45f43db4d938e7a329a6abc3831aad363e0a5815110e1362e15b836e9b0f3d0479e880106c62d6a6c1c2471abe265c45a8b5a9aff1a0c13b4d7b9a0617648184d77916226447b14d7389de000a3b1c7630ea621ba6b7c2cb0ca135ae1bd85f302a606e26b3c3990785357e1c185f911563d146af4b5b87522d6a3efc3a10fbd358e3a289e09abf0a947b8881a9ab717e4735905491af050c15e48ad915606e2166c8ad11ae0b326abc8ab1e8a3d446a9c2c90ca1353e33f87729a973e141684d478ec6199240ec5f9070620741524d43807600e41774cb3996623b2437c71910dd30be6998c2f01ad34fe356871c854f19ec1534d3b801a05b269bc2f3007e0bc2699c013001a035a22bc3a308ae22a2697c6210752073a695c38f0eda18043924d278752115a36fc3a90dbd348e1f181691f5534862ff84ab0bb2151268dcf3d20a9345e12680bb1a3d344e341867f05e9343e1cf861d078622bc5474d0b8cc6197c3dd4d078b3e13ec681c3d91f5533e634287028433086417a4cf58d621eea677c0e30c7d2d9e5b3883299d7189c41e4ce7852a017c8364ce58d121c0a3c7c7650eaa1e3a670c8132229337627d859f0bfe0f6429e4c739e7a31cc40383a103563d0479e86df060e037c88c82430529064e0c9818d003122461d08890860f0e8c31084b9060e073a483c811120d336601c803b05e90a9e153820499ab17fc7fb48b9917202124f7c607071a27ba668c8ab227927ee1de819713f5333627d85450a82167c2854cc78a06178a4e0c76d138130661da8c1899831d9c4e04cbb8ece180c65d48018c420ea47a08f3d100132f6177868d05e51dfe0b389c105ea0ad43bf4cbb82ce329a51bca37116932e64ab86b8996f090402c822c99673cf425c4caf841e0bc2655c16105e5329e2d08f46994718a40ee4c9f9e9e194260bc2b1182d326e2ff84a2992f18a40cb81dc992705dc3d88fd898a71ac43db49e193c21e5240ec8b110391a863508c52991f3d7c1e143dd8c360f72643c61d1c6d320e5bc829498ff0e2c1098c1a98670e2c1098c3298f7028c0db4c77870609aa639c70d2225) (ReplayFast.packedGroup 6 0x2b6056912e83af060c119815b22461ac46eb881310221a3c8338dcf044a08843499091098614dc2a48cb5221234120adc1d70466060c117804d1ada008c03888831102221c171897320963fec19683d11b9e130c65a84b102b63692196c04d030608cc6b6802300e2220482588831f360b8c6dc8589065a374c3ee8dd682b7056c68285370fce375a0adc05f1a9a074c324812b03ea07e40da83bf06621fc417d8dd31f6a056c66f42e39102412c1718dd722820cb46dc43d19026203c69f42e39026204440786b123261edc2a4821d21221a743938dce83af08cc0c188131022203c3e081d70d261a7c34e8dd71b9e1edc10e872683af1f04119822f0306353402681d70d1a1a3c6e98d6d0f8e008c1e841d78f8208cc11781831a9a01340eb8d6d00460b8c6e987c707a3375c8c9854910510b8e0118233102620444068edf0ee2081c284807111063e6c86f83d11b9611c438441d78f8208cc1178d4d1022203489186b1229a375a0c1c6990836060c89186b103ae0b8c4a886c10faa1f2c6e3915b1be10b8e0c191230d62089c112822108361a640268955209642442a4895d215a1fb4171832d11c2431c0398ced1b6a32440898495034e330a3f6c41b05db257485685a285c70134038801d003e0bb4039810b02260b8a176c2ed192214dc63242ed85da14dc6e380ad1b690bb668080ad19fd0b8e46d81a1020604f464a41d78306448c358881310221a3c8338043083608bc6aa8d5d1ece1b044aa904b065a12c46a48d45015a22346368f271aa1060e20d804d045e45140c18d3d1ab219b40d981d7041a081c3f082e30cee0bb23f0c02312ae25747cd90ad0bde01bc238810b0232044c63690891941060e0c1841b009a2ab2176c7c122c9075e3468811101a3b7c3bc87c10a120b8c7c1911c830745146bc841b0d3201340eb81832121075e487890d1116257403890c722be007c6388d71199e0bb40eb41838a9245146bc868d08361a6402687e119ee1efc6be87cb065a35a43f68c7110c225748568071003e333c176818290c3204c406915f231e35c23f6c41b1022007408c90c710c242b46b8895d202a2de46ba47bf9022203c358831f0f7d1f862a48811101e153c29b8d691afa1f843f6514588361a641178811101e453c69e895112aa257482590ad21221524863807318e2042c0898ca500be13d404681d3020633dc10e82210a6e45128a7c22f083601340d9914f22a1464e408880f0fd945463358699213625443e091508fdb1ac43da45659022203c3f686af0aca1ed281ac7cf2069463e1378ce4a23b19b4213911ca2eb09bc384516b8a26010c1b5835922d5421e1e59086a2df04ac463516b815a223413c508d8a1242328b2c80d101e4504429864d1b4145863ea87d11b85456e3478811101a14bc3f887709ecf20343e087c3224e35642978f66a2a345046a4514f92ba42b48a4514d8f8e1f346e98db90a5e1dc28a4c42722dd45163df8d7c8d7319a435c51439b72106c6225141901a203c325885297b32f646b4841f1b4144fe6a484171a81318e4068c6297b3108c2148d648f931f243ea8d5c97032e045d5829717b144de89b8413083e358289bcd81081a359289ad135081a105c6b451359b0a108c6b0513381563772897c4b11b4944a6409880f0e39449e3e587c91a91448e40988110d1e1992890c6710a2211d41e75115a2be25446ee5111901e041a886cd8d01563602883cdbd01563682882cd891ada103c624510184be38ea171c66d081a426a16cc2d905c504be164812ea1ef17fc745ce8b0a892ee64078bb89f330ecc7cc50f181c6135c7a150ef91563d14475817582ea1942870c3291acd437e011867307a93ad612f8eb4955b008c34c8aac917f0e2c7a98b250e411d3e45f8fe48cab19543a7406b8256074c035506b8c2641ac8794ffd8bb2172c29e44d99ffa27fc26c8a02a1a72b1456a858f155d0d7e309835ea1a317fc29e4d3b802a34ea7a3cf970c6917ee2fd859d1e8d23f61c5820711f921961c5836310c916d68c68701102616d2864cc110f8e0f0a861c76120c943062f689a0a17f1bcc7ee50bd8df21da43924f4987523d226d3c3711b4d42ee307858d0c6d42e62d281f4a16b0dec0dc4fd1874e0db263dc5f718f506ce02681b28d7f008435f47f7849e1fda5b7c3a716dd12fe1c684be9bb70aec6ed435786d20014372835704f10f061d483c09ed70e344e7894505ed323e1ba8c8e9b9b06c46e6430f8cfe0c3a712c6131ed618da709cf0b1fa2384c20f8e24a16729e452150b18b264532857c72305dd42961c08818a13f005c0b6509986fe06ea647cc8f03752d2630986150c1e2d22847c68b07d9413e30a904e9ee73dcc499508b80c6423a79dc4b5054a0d8c79d5077856a1d6c39d497f873a25fa53ec0e114f937de089810f022e37da838c93f0c7137ce08e811b1be53f067e08638a0db1acc3324e3195be164c55a4dffa0da37fc08c8e3091eb128447a500fa01e26ba7b8cf7120de04746ff506f9ee239ea817cf0b1c2640bc712506d821e044c6fc5065871e1c924f2c9e520ca184c835cf7f13390d7e1af86389ed73dac49e506593ca2d5e30990f293cb279414d829d16ad417600b801101ad415615a88a6828305040b650538c121c92828d0eb08b941261cf86d290e70e344394fe19fc2))) (q (ReplayFast.packedGroup 6 0x1e035801d0052046463a82331b1208bc6a0823b046220444068073000e1c4c05886c112ae25747cd90ad223a0bf42848cfb0ef243e46ca851919a502c6408880d0f821f4476f8d94800f01ac00e8029023231d401d81131952042c11d82331b1219b4011821b212e422415f81b5037a11c466983d311fe240c7ce888b02aa001c8a4407380d60074014811918ea00ec0898ca9021608ec1198d890cda08bc6a080230d1a082c6ca90890fa211c41ff86c080d708ec03580b1005208bc11983670bb61acc03383310d121a341058211041e01cc08582ed02b604640898c8108f632d20adc10b0232044c24a840d02b6351224ac3670bb6323465f847ba12e02340de8ed4881b1f44360895712ba3e6c856858105fa331449d8c6485fb012c8a442ed85da042c08c81131902445c65a42ed8216177c2e6811902260bb42518c79211232b2176c82b05fa0bb4636911719410bf66469117197d0bb601187d10d82255c7cd85ef0b1211c463e9089196101ce198820f0422082c34680670d6608ec03580b1005208bc11982ed05fa01cc119822f005202c419886890d1a01ac11d86b300ce084410782ed05fa082c3338023101a374c6e58d05009601bc4418f9b07a616242388db908721442039c06700e6056e6ac8cf300961f84360910b0f9e355428a8d4880e7056c03990ad12ba1b0488587d51bd214546e142fd9b4a35140ad8db085db0bb46d28d451b6211ec3e88cd70d823e0c2c042ed90560bb40118dd31b722fd486b42ed80460bb46ac8d490f9e3ccc86b42ed80e642b44ae91610d8108ee03580b10052007411782331ac2359469e8d6d00ce0cc4346820b042235e43e886c112ba42b403983670bb6042c08c811318e2329484b808d037a006485b814680d702c4014801d045e08cc2ea83670bb61a3c89183310442089411386b11a8236246c08d99015a1f2c2bc86c112ba42b403990c7022631d46548495034e023403581471ff102c6014801d045e08cc058868d066235046c4811d0476358489186b11b321f2c2af423b81621a34198801d047636341198d8900520474409880d05da11c423b870904de31d2176c66d00462fd41e9423b84660074058868d0662133411885df0b9a1b9411d84a308ba39ac6b0423b80520074058868d066204741198d8922461a4c17e40b1805208cc11880b10476103435983312246199c297859b05da1aea2cdcd6d1a0a04740118475009644ea297c0670d66400c29745378e5604ba297c4cd0d66019c8bd451195662aa43768a4c88f717342ed813d20063b1a206c23b0dca02c4014801d045e08cc6a0847b1b1108ee0588029003a08bc11d840d0d1e0cc46a08d95023a395c4a8440d847602c4014822f081a1a246a8847b85da4452206c23b016200a400e822f102620341988d411b2a35844a880230c8e255c63a8f9b208211c48ba8d8c8663204c408906c847700741198813102236246e586b3066102c6014822f0466204c4088693224602c411d83311b9508ee119822f00521a4c89180b11026204408e823b06631a24332423b9aa2056c6ee40b1816234f46b68d79023a056e3e8855e8163193c011847507a6240c44585a28053007411782330462204c4088c49186230e435980672246199433386890d1a082c108820f189a31543e886c112ae3e6c0148c4d186a177c2e6880d21ce30f4251847517822ffc3a583ce805330c462a87d10d82256c7e48ffb12ae3e6c61a80670d663114890851121ae0f3c014847108f630748948c510d2a30f4407870d0daa253439580b1045a0bec19883bf0b3604c44f240b186d60d8414a91312111007611782330462204c40885d50bb60fbc00e8c4918621a640ad80b1188a1f54360895520960c0c614823b186a1a3c8919067044208943588c510af2130c8848c20847708c400e80b1188a056c11983ef0b9a176c1e6845f04761a3462a853d05c714445f1423b846200741198c49016231141178c310faa0fbc1e6845f0cda056c36089571f36204c408880f047631345f790670cca314411286b10daa2f2c35b8c588477204c4068ce50e0209bc2388c1d005217ba0c1cd3f18a102c60ad8233046200746248699045e30c4407823b187a060c486895d22be254462680b118a9060e4088813030608c400e82331892056c11d8c3d05c630a42068665044208943568c51098601ac610440d8d32204c408854907ee01446108665044a45ba196c5690f7d0b8e0ad823304620074624869900a614dc1fb8c590a9210320c1c233046200746248183186a19b40ad8699045e30c4344868d0422083c6268c55222a1f444ab8f9b0b02309417183f70a920cb4614853718b210363f39192865b3e6c2c08c2512de1efc09e8c5902e21cac284874d079e1b9c4a642e38d32014c7e6908d185108ee118801d03af12c462886ad1026203c2598727052630820c1c231003a204c408868f20ce314405684b1187902b6117835906ce1114056415b846608c400e8c4907de08bc1ac8367080e103482c8417186a30f462280ad815a0f2200ec3ef045e08cc118835906ce060c00e84070832105488283c91b723694056c52f0a620bcc8b5401d8466060c1178d4d009a204c408815b0d1e448c83386b11b9e375c0eb890f111601c400e8c81015a36e411d80730a12047487584951b49) (q (ReplayFast.packedGroup 6 0x217a035c04d000e01646948d4d058e0b140358dd319be35b40198073010a049c0968133196a32046d2801d015e0cc43428dca80e700cc0038d29010a04b40998c8104c23692035c0071a520b1c1628dd30e46337a026c007048100b60038d2504be441c89a400980d6002200ed137003900a60148cb4801308d40044029995a104c6544009801201bc7358007219e060c0588029000634a40168c2c8053203c026802916e601cc4ab8fe32026008461e81d7187101ce0398d810d32402a039c40d0d82402c3e0878100e63662026cda51b9631246c4811d0cea1054026418380de204c40680ad000e060c171811d05ca34b46e589f51b190b96171811d000e097c6948d19085a19a472b867685c7001c616825f1899060e6508da882ab001c0aa8eb51a59055612f825d190902c60378813101a02b6343870280df001c1b5835904e6142c5f140099cd6001c0378d291b4a35b433d800904a608d46248421023a01348678d88801339ac0378d6d1b4a0f3c735806f1ada00240568db91026173440685db0e0633e48c682e31ba501be00480071026203403780031aca00bc33d83d11b5a1a540588183221630844ab84711f363f8c38483d5040a1a142848db117ca055472884111b41060e1728d648163001c0018d65005e094c8098fe312ae0b94885406f846a0024003836b0bbe0d642e6880d00de12946f7406f801202c420f8813101e01bc0c18007185a00bc3368813101a1a548858c2112ae11c47cd8fe307aa01d410282530e121a1462a8e5102aa1d1c62284118ffe2fc2037c0b1023a104420f89ff0246107c4068bed000e203c64e806f079611dc42c81ed1605104608e841f1026203c4fa89ff1a7e433c6c884b7024632a2058c0071a2a08d461a811d13ea3b1a016c42d16e1002673580091ada00b40568bd8805b001c68a8d7104be0dac1ac827516e100262e685df094639ac00380090ce600b43488411083a11d40018db1194200bc7329013226e3f8c0588cb888eb107423a841f17bd1076003836b06b209d46948da504be11d45bb441190262044772402d9cd600242e685df0946001c1b5835904ea1fcc208802d0d2e10742b2847516da097c0398d388acb01cc6da441d883e44dc5ec85651b691046003836b06b209d47358d291b4a097c23a8b6d079f10740568db8805b00b420f82e5884e08d461e402d8ce6001c732800308ea001c40686bb0822255c0168f9b19920f3c17285090e153996339802f04be3992004c007101a36a46968dcb005e19ec20f8ed50fe6002482d89571f363f8c1ea82050a120afc38540098d2e01cc0044ed59b96001c40988110d22377476a8ee58d26199276ac0071a5a19ec017880d20b605544ab8dbd1f363f8c72887ff07aa08143a38bf09d8f433c6b04eb584c631a2735c80d101e1ff41e588549ca300bc7cd8fe307aa1d2c1024e4d8d160cc270dc033208d385e26b8f369c2b13ec2ce853c9be309e413a808d1f8533ae1d88cea9bd30d8c1aa82ee92fb02dc7ed40bf817e25f2059c0b302d5375e3448b789b9f22240364dc796de3cfc4354d7d8646361a6bac7f103010abe15791189a8b0dd48704d018bda10ec8138ce499f703e41dc8fac94130ee45044ce586ea160266bc35305793346155830c99870eac6614cc5818a09ca3e4c6130f91330e1998fd8997f0f2c1204cb199a224fa643c3a70e2a03946434ca590ea206a650c00704be000a5f1c36b17c53246003827298fb03e464b4c5f82e20722628c70d209130a61d186d2984b097c0904c218cda00bc2084c1d915642625fac12300d92fbe38086ee97c7001c13a41b7829202640db4bcb86fe098c0dd4bc1800e0dac1ac8274955b03e40fd49e59e8e35aa486c391121925ce3f3888e92df106c708494da04e0f0a49dc4d10c7124de22e85b0924b394449f490f8c4e15ea31acfb10c6924360628f6892071d1c7ad451b9ad6249428d48ff8ee61512470c0c710e522362b0832091173d3c8d348878c0e031c0e44883872a0722414c3851051219e3b0838f05e52186300853e90573d7c0dc482985620ccc17947ed8686081c17a47e1873e0db23e7c93f1e8a165a3e4c4db0c7118ce80e86328f8704cc277474d84ba3932393cee5131d1ade7858419085e109477a464f8c4e178a205c40b082e3852324c4231c35191e30a83a11f8117be2138c5e8b4710742058e168b373dcc27b458981c61b7a2c0c39f078511de23b847516a9157e39e8149140114be37283d381322d520e2c6751d6901be216866d00460f4c0e2806e892b1b5c36d829488f7196432f8704822b06f44b480d9002e094c0b685090be101be0248115085a01ba038c04b00e101360268021126d01c6010807088f31f74342881f212902be12e802708f2099481f80ae84c311dc130440d8cde19da1eac02f07a91026317885887ff0c0c67943118fa2056c6e142fd87f215e2176d1270f92371a11dc3831ec2148a056c64b01590846317885282b71f3c3ea8d5882ab435c7c1903481631f0c3e887cf1b6a35142b28da0815b1ffc84340739022203c35883110f6d01ae406880f0796193442c4029a0b230f420d8d80803b36246b684091b49001e0038407219e001c00e8233046230e46c4842d085e109c6c08d85015a3582003c007047608cc00e806b1b1200a41e888671b21) (ReplayFast.packedGroup 6 0x2c8a03ac80d101e2162026c00900d61ad402640478002011c8a040738a623c742d8813d0b05011e00087f10fce002403590cf0d6a001c1b585df0baa0d842e685db043e090402382950c9601be0938547063a02147c8803703ea15140e98e5c808f204440982210cca203c7ba402d8d2e1a546f64001a19e01d4037802d00d61ad400480071026177c40885d50b9a176c0ac80011a3a1a6403980ab015e1ac433290cb0cce060c84d804112aa412c18183f719e2011c0288791063e04f464e896b1f6902be2ed85df000e17542e68d1d00e6204c408880f0af22f9c5f588030d16419c3328d3104421c545cf40ab80ea00042ed85df000e17542e68d1d00e60024035815900de00b435a835906ce02ac3be857917ce2edc8578802815701d400085db0bbe001c2ea85cd1a3a01cc035869900120564037802d102620441ac880d101e0d9c69c86b1128e199486586670d0e0bc484d8d2d177a2efc5db89550c3a15ec3d281770f222ebc37783a316b20c3437482ad129501ce00385490a9a153c69c87bf19e10006004806b02b201bc0168007102620441ac85d5101e0d9c2ed866f01561a2c391866505de1a4c35886bd0af2255c7f18001177e2edc102822500562ebc3c68cec800301ac337800902b200b4408881300de02ac34586650d261af44ad8fc912aa412c4ab8fe3101a001c1b383590e460bbc3bc85090bb6175435885790e7a01d44078073015e43d42a6800117d62fa42ca9013044217ac8528b9f130e02c679e8b6e815f35041628cd280e701cc6ae40ab80d619bc004815900ea01bc01686b5000e204c40883590baa203c1b385db05e202ac34386650d261ac435e8579100625545f38bf31776412c30c8225015e0c0c5e6854d07463342055c00706ce0d6400482f100d619bc0ac8075005a1ad40558d511b1a377434c909b058e255c4aa8bbb1fc6412c40182050606000468483f70a921efa055c00706ce0d6400482f100d619bc0ac807500de00b405580af03061a6484d804112ae25544ae8fe3209642b41328303016231b467980b3827a45ca058c2c70d7e32346868c5500c604f400c80b3010902ae003836706b20024178802d04be2f8c5ac407580de00b40358009000e177c2ea85cd0bb634946a4866f219e36140ac909b12ae3f8c81b8cdb0e46370c0588fe50402009c1f2850b015501be016806b001201bc6b490cf000e34943378811101a36140ac867921360afc05889571f363f8c1ea80750a121de434280ab84be36f2037c02d00d6002486780ab0cde05640378d3d1ac21a6484d895712aa25747f1904b215a40dc18186bf199e33dc61a803300c60214876812d18e101be0ac806f1a821a6433781b3213609f4618895712aa332c0ab904b07fd056640885d5101e176c3e0894705d901be33788110baa203c2ed87d502b201bc0ad81b31b2a075c017866f102220347cd8fe307aa01d41028509057e1de4342825f1b19056e33788110baa20342ed8c3918aa19e484d82bf12ae3e6c7f183d50b8a01d428487790e161a143ee8c4d0af23164376854d17d101be0ac866f1022175440785db00de36540ad81d792ae2bac6cc87dd128d056e0ac8d95005e20444068f9b1fc60f542e28075040a14242388253057e1de434285111b1901be02c8e9702b21f5433788110b9a20342ed86990cf2426c15f895712aa3e6c82583d5060614240ad81d719d209843bc868500dd075e0ab841119fd056e337909b12ae3f8c03a82531f36171423886250966056c6328c6102af04f4019815682b742ac64c8775192902ae00385df0baa17342ed8d111a2a34743ea866d0d3202ac00186770c4a09f44aa8c691992412c01c8303096633c464e808d0a4902ae34c80071a221f540d9827d185a332402c841080df338c67686971cc900b603583cf001201ac171873d02b6001c335806f1a4a02c48678d850d3237446c284130d6a450c0038d25005a0802037c2e30e7a001c1b3835905e210bc20b8429219e34640eb8c391b0202ac6c680071a3201bc12f8b6085c70b8c6a4913f1ab2108c198868b1a790b8e17282e30622105c21484230836105420e84210662443489a44218d161a146b8441d9b6244cc6bc441b882e433c4098811226a36546c8868b20cd105618887d5082e001c34a90cf226a365468c872319a61ae47f69036882300cc5ae43119b860c441e7d0cf22690c460038d250cde204c408868b0e46199466d86930d6240dc1768dd085cb10bc20d84271b8636147268d6885c7311462a8417084630e47268c3482b70c440ad8d4885970c946b342618fba1c2c849853e83af02c420b80ae816335241638dc2815f36541638d4080d701ac0588811102602bc406881100120b2c0eb800706d6177c1ac85cd101e176c13086810cfa14f413a885510a619340f881ef094605bc06c818302aa291a130c81310220982165c81310220d641b3868304c31a9c33241ff9026203433e870083af1fbc6a74183800e060c6888d35059233220c1d057058e0b2c66541378cfa1c0a058c7fb228102be362910280e7001c69c82c519d901ae004800706b20d9c026805900d601cc177831d000e34a41b58359190209cc12e8a4680e701ac02680590066001c694836b0bbe0214093812d196a025c64080890032009c12e8137027a07fc68288bd009e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x123e30290bc809b123c02645cd8dee20e22e2c3831b2516560d689de86170c94185456586f635ba2a7c8db185d141e1b2850686130dc4184454d8cfa398a290c33717f5146e15a8caa861f19f418742d5800e0b5228bc62720360ab40eb45118a86142c19e44b3929a18da258c3930dfe3b12251c80d1cb511de1dd836e88eb0e44662442f8bee323a135c37b04d510b63a487410cad10a62c5840287ab1cf41ea442785e2108e2af82ee84b306a447688ef223222ac12c9098884321f4672441d864a106e1bb88271031105e1bb832b1116247a20acf932175104e2f58c108823327c1e1440d8c2218da1ffc59100dd0f962f5863687ab05242fd43cf8c2620ca1b0c1d905c10d662b485b6867b1824441433199663392196c33d0d9e200a18fc9591cce3aea188c75f194d0bfe3138dae85db0c946a5423f8172032c00c420189aa27fa023cdf71be637f408c8e2e803b0e1400e804706ca43120d3c5d70bba15e43258cfc82e717b47d3415589ae26e206dc62f047e2aea023c0db075a3d4c1a983ad070a00740d3826f05ea207c12389070d0a036c100862f190605cc5028313019e30cc17687710a1200f4065815502461cf43728099119a094c38088530cbe1b64389900d080e13d40e5888f03a6076c68584ed0a42152417f8311000617c474880471c210bfe31784ed05fe0c4684e89bd103a268217fc0031d523a847438e971d450bb63f7871282e7048c13782f50d0a207c50286d702e61c044b580d103e908060d3801d04020bb41378b8c85db0eb406d83531ea508061d680db1ea60d4c0d383ad048e036c00e8a0504de0bd43428201019e1bdc18986ad1269080600e81a704de0bd4342873d0dca02641d680db119a091c1c28907140a0efc380865f0dae125418980df019630cc01e87130fde40343b88ad503d219144249185040220744968a1b145a18fc5b28785162d08065208a9515c218fc5b287851819069e1238f5c83371bfc429415580be420a00ec24701b60e141d6801d13520d5c1b7401d848e0074094c2071e71007601c80db075a28141238313070a1b9436b8005120e00743439066803b007432681311189044635b8e130b4600b62058e0e803b055412383ad070a04a437e81a70cfa196433380db0dca00147a982dd119a241c1378039037a281412982bf077e09fc389821f025a02140b68407003a21440f48645109238543db819b0222080408a88c11fc6417c4ab829f05fe00b473681171db100b601682ed1dfd0bfe77e81171ced0bb64ca8aeb1d4d007609483ad048e00e406d8a0506263dd41d681290cfa1c4c09681bd03ea036c502803902da142437e81a7043e021420386670dca00147a982dd04de094c15f83bf046e0bb400182010eea230c7f18ed91df63be44b8895700390bb61768bd309ae280a176c2ed09b62b52176c4d1141505561d681290dfa19f437d80db0dca001401c8a05037a192c0b68713043e04b42a38db703ea16b404888530c5614b2094c3ad01b61b940028247070a241c01c8a0516f20c4a06dc38506ce001c17880db17c61a1418840db82520e141b3800705de0524178873d10260dac2ef8811101a203c1d6831f10a207bc0f4864d19f2036c3b881690a76058464d82ed02aa2bb45008b8713c62cbc5bd8dab115231ea06dc81306ce0e1400382f1101a0c7c67c864d03de0bbc0a4873d0bbe1734345876f0946036c0aa82fe863f0d9c1c2800705e2203440788530eca0c464098811061b0884332430392d60a52094c38506ce001c178880d101e07c4094876710a50bb6833831282530e140f881eb05da0d9c00382f110260dac408880d0ee21fbc1818be3025209ca181c367000e0bbc0a482f11026203467c830302aa04b412043038e7a203417fca1714022962176c367000e0bc4406880f0eca214a06dc0db1a86427a172c013001a0352171c517039d0b1e2fb80a3191d0b1637f87f8855b093c85f427d8eda257c69542698b123ec470b42658c1e01ba130c503031e15f212fc017002a3fa20ebc7ad0f4e19920d9c61514f9061630985e710ea165a0adc24702b5060e1238fad02b73da46eb827282b30dd44158ce482af22ac7a28d92815f22ac7a28c6b1eae2062056c5f302a6146a055c26904da0dba03ac04910c501ce36b86ab0cc901be2f38636801731ac00582a480d71cbc3ee87ba809b1b64048846e8097100432f846e808f012c09c818500e100b634b82fe8053016c4bd401d8cd61f4432a8950801317ac3098ca4800301ac35a8009000e090402c801d008e00240358001219e177c2ea83610b9a176c014802d063a192c026841102663e4404281f5001e36ea026c00700de36446988c891b5a0134206406f800e01bc001889318f101be00385df0baa17342ed806f09623472037c893096231d2016c047222100a6888832d00b2433c014812703a6312a014c02d000e00a46c88d311bda3554337831d0f96426c644804d92ae3f8c8764029800e01344ab80291fc63464876831d18e9013600386c1201634e43e58d108053001c4ab8fe309863274876831d18b9007600091410002192c003836706b2002400087f105e21f9c0268059008e01ac86786b510260dac2ef85d50b9a20342ed8075063a01bc13987c3003a00a401b8073010a060c0f280ab015a0552055cb5101da) (q (ReplayFast.packedGroup 6 0x1f2c7b48273039202ac2e489770f4a3a7a4bbc583184215f23e4c24717e11d2e70b893f1e8a24f479e86130f922fec1cf8b570e962e44419869b05f60ddc40d84130ce21b5439589769843169c8674c198c5e07e44b585030c2618a410e8c19185e433c2d38c210af930be2c18c218efa20c41d18a869833140c31487e116ae433c3be8c2e8fc3160c3f0857a93cf18a407d8c1912d51d4631781f917e6279c31784ed0ea2063c0ca8c1f019630b402347518c5207741ad835d0772041c3a88c20985f169c1304c2d819600cc19e4c218c1220340d686190df61bd44fa8c1b0c321bd437d873b0cca089c5f88c1e8ea30e443f887510eba1f7440f857f228e0984371866507fa307c065820904f5307e0b8801901720cf25c5cbbb0c31279e5c58e5313ce2f8c44ec89d02e1279e19e80b913cd2e2e0ec8609101a18a41c881ad048e2f7c5f8833d12d6140c2f1804d126a18643ee82608f9316fc5c5474b8e961f2239dc5010e751f862c2877d0fc1306e00b8c198a0626325f9c62f10b52fc61c88c1a85970dc41654b9795be16445654827904e2e5a5cccbf915c22b045428acb09b62fca5cbcf3d0972104c74288390e5619c4693914a97172fe45ce8b8b17322fc45cb4c178b7e29aa606c29b14dd1f2614d8a5c8e972fe460687c9157e1d2c5454bfb97f22fec606c29b14c92fee3e48bc38d76298a3e4c7c9127e0a6c7a2859714d92e465c88a8f17852fce3e7863897e3165c7c987c88e970c943a5841a97d7016c2bf4be987f6116a563c7450e962b1a342c7790d0a42025d9cbb309a62e2a5f3cde91e560bd25f2c2071eba09dc40f898097c70054006817097bf06b412387cb027e128a5ecc48709d92f4e722810f1cf52f360d689cf1352092425145199c92390c28c8e3297971734332445789fe115a5dfc3bb048e06b42518393101a31fc1a98a05120e1bec437830297771bec37a8664976f32cc6a24baf9eee0af239bc3170e6e33d2210c93f1292355c210474f98ee3e5c3a74b9f86f606ea472c65d11c92e363728b5e96f70f6c253486d90da2472492c9251c2d258e2f586391f2624ca474c8ab1e7522ce459886a848b0914474487f8c2a21fc0d948119022401a378c6f112c623a2432c865117d2b0e7a085f68a6b1b7c29a811e922f163c561482f856e25aa34fc711105e1a7c26244d389a6245c5b74675927e19d25bcc3d30bc116fe26b85be96e317ac5b8863896ef357c49f4b73856212d2451c33311452dc649e8f410b112db68458cc296c3095444744278716081c158842696bb1bec4374b59837e06020a1c14316652d467038f9307fd2cce03181a096470d0400e4a8f89a2280638a9048860f0ea440381ab1e823cf4183911891470e1415884b5160521ee1bb8a8f115e43822fbc5f91152261c5e58522858b091c162445782be340a217c5f7075210bc22b901e83131d140278f631402263c09c815110f606241528e5f11452c0e45a8997097234bc3be817719852bb61ed917693ff1abc4ff4aeb83ae252a3c5c8a9127a261c152878b0c7129f63d88cc294171d9c66e4a038ece20a24ffc4051f52018411b49f58f421e5c33249df866600724cac37502fe186c171497b8a0225924a3c88f09f618ac11b89470af925c61c880c50391257e314918903b925767da833c819b02ec06680188cff19fc33e861892b338440898e7292af0f642718ffd0949255611b881d00c202544b58102925b180c27d892c926b1fc430c450b89f6180c49a876d1a56059c439850b0a8925460268618929b0cf43048ccd0c31252e31384fb077a462444781dd1d3a251e2c1859f1f0d24d630484fb0eda059c496c59f0a8123161cc84b291870ef43d88c169183140c0c7815d1d31131e30884c681e303d40784893910e07e220ac5eb082a247a445d113096e1b7a1eacf45115631ac1ea86508b3b188c2ce45518aa212e242fc5f910bd220e0cb87b11d3902b63a380ac8f7b0d4c20c4723856230621e9c3d90e461cf43de8ffd0dca0f4c8184863813235ea42fc39f06ee05641ea8410813f020c04f483986ee469a415c787074205fc1ee482786ee0e74864481d8c523c7a3f9c3851dc51f4607280e316651f2e0de8e9502e11efe4b581dc8f33180c7d785448a231d7c30c87930a2116fe35d85bf190d1e0635c87759f2e09aa3a7c5f50f911c8e2ff8a010ca205244c78c3b1d191c26194832714e51ba6540832515451afe01c8dc902d91af6149808d13cd1aee1d384d70e2a1b4a35cc5e90f911a661e5801c840b3fc410246958e76229c2e485d9095243aa349c6850db2199233dc623080919e62f585930c22135476b891e8cef1e7444746758bd6385a339c5eb1dae165a336cde31e91167627d859d0af919ae3a986698c063ebc65346578c0a1c9232ac31b062a0dba326c6ad0526446a073c81f01cd192e15b912a80e31d3c0384645a09a0fda29dc53b1e9918963cc82b9064118661ca90528a3f0fa41f58491090a147c2f145f3802200340d045f1836242841ab45ef873e184c6ea45d78e7a34820c1c3b3048e08a44068393030642840d88d8a83070e4c40683b3048e0d5c80381828b470cac259430b86e20c2a055c007015510660d78c1e881710642054425884a168a20fc41f0bdd0c46300831084c318a4130425f8022097a059c0390165) (ReplayFast.packedGroup 6 0x2f0e2c18e9f164a11ba374c6e9150d229614d88a50b222e925dac6e915260cac5384bb38c5e21725d5c5830afe461c2ec8960973b075c2c14b99896e18e2025c04b13712ba611f833c8e470e7c49e8ae91291091619b872281170a1c0458244972313444d84b8b8b923b0a5abc6e30cc925be3a881f88e1325bc4d946e98e121ba238fc3630e3d281e37e8c228d771aec00c496f8b2226ea47bcb250d8522762f585e7140d20763d987e98f56199237bc5a1103914b60d685b90a5a11ac7d742918f5e05744f78391035a01841488f29120d012e317804b10b506fe5af857a809706fc025862f10b21a963b08180852327bc3d780d10c0e0e440d68061139e3ca4235836104f61bf437b866507f20004109c4ef094a0a4425441bf8c5e216c31781f90096230410980b9019600640df81bd03862164633876121861bec37a8bbb04de27d41fe82f50ffe15fa343c591175519a61f690eb0d021a1c47b42138c5e084c42d44e98fe21ffc179441f8fba1fa41794361800e3102109c04b037e18bc0fc88590c521d8410987ff06c2076402f841e86c307741ad86168427182486186f50df627d46338bbb067a058c3b0880d118218a40d68669228e0ff435289cf1e52200c1b08096837f18bc42d862f03f21d440e9804b11820e44109862f03f206fc2d3875103a606542a384e8883f2f3419e41d59e0e107c4b78ef0837f18bc02581f903aa074c0df42138392172c42b821304e60d8c7f58de890af06548c48f29012d06fe46081950ea221640df885a8ea302e45c841bf8c12430c37a86fb13ea319c5dd8761101a06b419e8163139e3ca404b82e120c61a9440141b58bd617a455f404b836a18bc0fc81cb0096215c0df8f8f0f5e034460683b9113a04fc3a84951952e0c945424857837e1ebc068804b0c5e07e431484c1072e057c42b87330b0a168424184d70b7624fc7a28c0d176a2f6c8968bdc926b165c56547bf8b92140c62f475d9e3a00cc22f46c38d861b243324751848e0e440d68b5689070ee43df44098c222e620dfc1bf08110d761c881ad031e06540ea81d323120c6479480b9189d06fe5f9862f03f206fc304880d0c5206b449a86f5183606fc2c285a709b216ec49f8911126a1b941c8860906ba012c3a88171039202642418c008ea318bc27683910c120d740fc80cb185a072402381d917be14ca1aec62f06ba06fa240c2bd16490d762d0885a837f18bc0fc81bf10b60e4430481c90172032c8c4862906222ecc60f866900c20d7424081dc8cd315fc73487dd0f422e2a1aec0b901964624304880d0c5206b41fe806103ba0d6c1ae86690fba25448874669a28e1d445dd86190dc61d7433241bf8c5e216c0df862f03f20e443348bb3173a0ee45ef4bb38c12203431481ad002e140c13085e30fba11bc37a8618973b18bc0fc8629037e0e44334853303ba0d743e546699d3a19a449441bf837a06fa5cdc609101a0e440d684a304f60af437a8501131906fe31781f9031e06540df8c1f185a074c2768046837f18bc0fc81d303aa06540c781970c1220343148391035a13ec26085e31e52128c75682bd093e15e433086190a7a2f640df4b5799220dba44ec2470f5e0e443e5453397c6394c44e404b8c5e012c299885894bb1b1c11649e7890e011a42bc1ad0c5e07e4314860709f624b406884c10f5e057c39985331d3a207435787e110ad24b68c585cc8fc313ec3a989f50e970f848684733832a074c8c486bb9e52347a299c7af01a207e41cb85330d76216a35cc6290d711aee0c086ff0c5235d43ee86b984c215f478e8b5e8a671ebc0fc839703021bfc068818f1e9a09da1cbc181101a1ebc3038629035a13ec26085330bc611ac23491891f5e40b41fe881c809718bc0fc8397009617a42f58733157d012e3a584c10c0618bc0fc8629072206b40258197031e06540ea81d323123ca405c80970bbe3ab41b782bd093e198431784fb0d7215e429e8401005210c402346b98b3e411c274c4e9008d0e5e0c78197035a1d2c26081951e5207541c881d3231202e404b85df06de0af4330849f0c523ab430184fb10b6168427685790a7a06fe0148046809718bc0fc8629009607741dc83970e9613ec30981bf0b4215f43be86b9106106fe399874b0c5e07e4314804b03ba0ee41cb8613037e135c5d98639127e3d1435d8b9b123e2e720dfc4fb037e15f43be8b570d73267447586b917851cce3a584fb0c5e07e4314839117e61684494857d0cd31bec37a89f4837f184c2c28637129221f435d8a6b1b4e2972025c62f03f207643a584fb0c2618a40df804b0cd220742c187e10b0a1df45d986371fa224fc5ce8f45123e16845cd46698c0613ec1c881ad00c2040c04a85e3000e0004840859f0b69012e260860309f618a41c881ad048e03f407d896b1f5e37340a38367056e279c32d865f0096168433487dd0af9012e0d6860309f60d9c2f18faf0f6e1ccc2c1892d009506fe31781f90e96180c27d8629035a20342f1809508de1bd40df86188e971d2c55bc5e70bd22ada5fdc195031e3ca45f84b91819646223a8c5011bb215f23a5c75117e61f0431781f90a921d2c1238b91032e231c3e48bf1831e0e448c48171017207242e58096972315245f987c10ea21d2c31781f90772385c49e8f3d0c52077460c8011019625de1238391035a))) (q (ReplayFast.packedGroup 6 0xfe02583c107960f143d781e10c5e04142a3803f0b4213040af88a507ae019c86c403f8f4a04143d78171007e00cc06584ef0d9e09020b8c171114a36ca2a3c3c10096211c08385cd03c204141e287af01a206b41c3862f0a8e1684260815f0b960f5c3ae85d31c6e1bf45ae804709de124c66e83fb0fde117a2a3c62f020a2f8c2a3804b108e041c2e68797169d151e2d3854709de011a3cbc7a10f2e27d4503820b04ed2d3e5f18fb5078e15fa518cb9b14612cfe4088a0693cb373450343c180962ee44f2884707960f042d08603043a135c5e7870d167e2b6c1d481b50da52cfe5a78b3f17792f3e1d68247035a0e1c673827304f2072411980ab034a43f44014bc99f6e2c92204c61314850f0626b804b108e2fe420483c114792f1e2ed8de106dd2ef66148a909773012c4f28847176b29a426b8b9b036a21fa5cdc5bf169d1f9e2c187e70af52e2e2808de1164a19925aec01500ae016c2bf89f51d3e2c92590c08500ae2faa58fc1911e521952065c0cb01fe011a577ce8f100527960f0804a8b1f184c2f6858f13c90bb654b8acb05da28b2574cbe31f69270e1c189c2939303b40a749c3932e43bc4ce494b8ec2252c433497788b200dc230496f938627224aac2f3129734dc81948f78c4e1bd437d8bb903ae406a452c19903220f5a441d0a32065219610380812085208648386648fc319943ecc1070b991b2641a86c88ef71dbc3a5475d89f615e403290cc8b8317041ff4753979e301c399ca7918051ca658a85bf15dd1c9e3028ff48d9317340eb46bd90de145a35dcde50b221c9a35cccdd0abe341a2f2c5e50c5206bc2d38b13161613ec66e892d0b960bf43a946919dbe09da2e5c5a10f421f822dac3e3019e129a29bcbc9181635ac5904533978e30246b58b1e825f1ec40974497807641d2135cbe1160e09ac5de44878362331a240c501140d11de24b85e28097012c7c64419842e1a421ebc6bb017a00621cbc3d7136509ee1e4906104f50c2e407824708ed0b8606886ff094d0b5e1ce8da68097012c4dc42919b3a19a422d4245964a075a0b1c27904ee00fc794410d8cb2197432d82bd2079012e025862f0616043417f85a10f3a189c27d857900ca06b440786030bc613041c8883f02c6057c7d78f29047e11ac2da827882c70e444b781c8829f1854797410d8616012c41f862f03f20914025830b0f3a189c1c8888f021a04bc3a88195120a15e42e481c903a618bc2778418825f0e5c2bf410d80960c2c3ce824504c2223c1de8627101e0e440d6862f05221d440cb848702c6053c3d781c909ae172c0e98857021a43ac1ef8435025e200c16b8779093e40ec41042d798ce01cc3bd412f8d560e440d6812f0f9220842408720825f1aac633807310c904363ce888f080e1f0416b87fd0fde110c3648729025e14cc35e810d1c92392c72185371c650b5e0408462829f012c185879d111e189c12283bd0c5e0a440b186ab090e0654130880f072206b435c82e1029e3c740208e9b10060b5c45f42e18f3a09841de880f0d9e118c0198f2902e20b841b782dd10051ae6317804b0616091414884870ea21e74130873303a600cc0234163832e1d441308391035a15e483185c90392074c42b81630d71121e0cb87510f3a098444783bd0c4e203c1c881ad09da181c3d7873313de1ae42b686ab125a178c39084870fd51ae6734875d057a23da148c79d04c2223c1de862707222e2c2be857f046e140435583fb047e072414884ed0d721b2402084830cd11b2623186c90d8601cc12582788d7308fc1c880330f7e3ca4241820720210a461c88b8b039215f4280857f0522281c35c42458c5e07e4317830b0b4e012c2778245032e074c3ec88b90f9226123ecc751008d1af67108e111c4614dc70145339c16043471f412f9caa39fc737812f1ce5106670d8046848b0c2c2d3804b0f3a18bc12281f9072f223c7c38236848b0c2c02582450c5e07e43ce888f0d7a08da122c6270f3a160c28185c9072218bc0e481f9077a223c11b824512ee14ca122c245223d0d7615d912a861718bc0fc804b176610641cb850b098218bc27684d70fb2161444186e9068e0d7405c894b0efa2a84548830b14fd0d7644183bd072e06b440786270c1213ec2f1850b09820e4419e8e3f02be22944aa895f1cde0d74124810d0af2128c70581a5117210dc29e47d980962ecc20c839709ae18bc276880f0c4e13ec28584c10b76250443b8ae9017206f42ca894b129a303c3be873d0dd21f6456b4ae9872e06b440786270c1213ec2f1850b09820e4419e88a5192e1ba41a38e3f1db639bc2cf810d1172382a452c3bd0c4e074c04a86dd128e11bc60790fd1649106631781f900960ef45d9841907ce1824313880f035a229412382c518362ba2452cb5d114a3bb25aec04b077a2ecc20c83e70c12189c40781ad16ba306c5ec824715d32ba411b8c9717e21d44007833d007e2e6a574c0fd176a2ba21f3c6f507ce18625dac3bd07222f7a5aec0d10f5e0b140c0853322fa0f9c11b8c970e422fec3748347111e30b42b48d46883318bc20c81f88e3f2ee4189441980962ecc5ec88c10c4e10640658751090510661c881ad077a091c483880f0832182419e8bb50e3e2d744474bd995422f3614d8a688dbb1b7472c4bb58f4e1eb45dd8ff50e3e2c92374cbb50dd1) (q (ReplayFast.packedGroup 6 0x28c2072c0dd0f4a012c1e28647007e18bc023807b01020f5c00b853715661ebc09e813f01ca05545e940e59eb2038c37b83210efa1ec431f8b9681bb135c0728e7b009603740f087d081cb25d431787a507f601ec2218687013233f403484d700960f1401f838701ba078411f87510a6a140c48740dd92ea18bc3d283fb00f6110c343809919fa020403484d700960f14323803f070e2c2455981f51c2e005c1248629127e250c4888899023e039406e823d04ea039c0ff8865075f3ab45e3857881bb0ebc22c8edd079a03745d1475181321d4411f81c30a6a3edc4078627164a306a4bac62f0f4a0fec03d8af308871e941fd8081088608c411c82771d6211622efc3c5070e2acc0fa8249012e18a47ae85df1d5a418a221c03f0f4a0fec26b8bd30c8e110c1e38c971eb2038c73789751cf90fee3d2804707f60fb622d8461007a1b341f643fb808e18bc1fd8af3878e1a1e64b81f5047e06f4325c1910c950d164218b970b7e1a1c1a24a31817a034455949e78afe15ec31388531b2e06023d2c4d70f4a28c44f382231c7128c63d290cf09ae00fc51880570afe2d3c8728e7b1e2a130c7824a318f4a38e426b89e7969e2f4a3f3c27704f2081c10583631e522e2c0a347a589ae2d3c83747a195e62c123cbcf291be10ff65c783fd166d18d62dd893f1e8a18d41fe8b351686247c5a245359eb22e5c071853481ab182c06a907322cd071601081c48ef3189c7dd83c71c55125e7c4849704e9151e5c585828a6f005c0088e5312bd0f061b78bc71d3e15f21d7c45908c200dc8474345980e16fc5d2427b958a2b6453f8dc1144d00fe01f804b0c5e0d1413d83870b4e00041d6824719fa0dbc59190b9043a37843148847219e1f9c3cb818f175e420a13dc03f068a42e40258847068a16842d387fb007e21342a384d70c5e13bc2c283870a6e0ebc729805f00323ca4042808d1eba09ec1e0858fa19e07521d7c3af0c5207748238bda8a6f012c42383450b42169c3ff803f109a151c2c284d70b7624fc7a288ab0fe2033c6df8bb90dca2c4c3bc8bed16261de46028537178a163c58c47798a46206c1be8af48e9f289c2578ad88c4b18a40ee8195010a257c04880468bcb003c104846f0cbe32da1a2c03f0c5e0d140fa45cb800e32fa1a2c04b068a18942a383cb01be00fc42685cb0bca0eb412383870d9e1a14034808112d609846e687a1140e3e2404c8155023e22644a18e168d0b3dec12382410526088410483030b9a373433246258c5206bc0258345075a2c8c42383872106325c0ee86ad031e3ddc590871c8a8f00fc025884d108e151a0e6c7d1039a28c223bc27304ee0dac4f384768a8f2aec56d8a270e9e2b621a2c04b068a172c426803f070e18bc2a387970ef201ec59887a50756330c196862516ba08c43424b318c5e012c426877900f61e5c37b4779868a1e5c36787130482017c10586f70f4a0eac196862516ba1de22a3c5cb0d9e012c1a2884d007e0e1c3178b310a8e01ec0408c2b046208b437b88030cc2196432f8c5b07ae304c09e8d070ef1151e59883c70a8d2cc664b81f48a8f1b3c22f846109da0f642a345dd8bba2f1a0bac8b51e8222ac7a2893d02e91e5e0e981f48c8f0f2c02546359662191c5ca45cb809600fc1c3862f0b962c8c1d686350f2d2c8615e8ce08c6b091c67e81f50c52074c867863495df091c7f7815b1a3e08246e680188fc30eb412383871f12032c24a87008f2f087c123821d068a0eb45918001109a0e1c67e81f514ea0dbc5e386291d5a063c15e849f0af2197433188031faa08e41198bdb17dd172e3cb88e30f2e172c02583870fc21fbc3f286c5047a2bbc0678b2095df09dc1398a0706c61cea3f0c7970b96012c01f862f179e21343f08a7583ea0f1465147e1868a0e1c02b8e1b010a08246df82730dfa1e446f481f50c52433c53a84fb15dd1e5e2e5804b007e18bc5ee88470f2e1f9436586c50fc214040fa81d316c51e5e3cb81f4836306c47e74bdd8b96012c01f862f09de2f6e0238bcf819e02f4559c1f5078a257a2a3c54703e9172e025884d007e0e1c2e586cb156608f45e78ec11307260c13b4bcf8b962acc227823d0d8a1b2c3f7804b0c5e213401f834500020e1c67e81f5078a18a464b81dd032a386c042854305ea00c43058b8b04ee178c36c87009773081c4c08f5c976b3f4c2bf4b5d83ea074c74e4ab38c5e00fc27885cb0d8a2acc3f281f503a63ecc2bf4b4f8c5e434a559c04703ea0b9464b822c8b97012c317803f0b951bde1e390850afd172e0fa83af0b9613ec4788ab303a60f1c37b4ab38c52077453ac6290f22433c2bc45cb8b961e5c471c05511c51e5e1c38345075e074c31481af0e26017c08190cf049218d62bd90d9178d172e1d78629068a213464b81dd032a151c0428031041209dc65b854d1d9d151e1d7862903ba325c1a2884d0e2632fc10583c70f222bba01fc04b109a00fa1fec6150c6a06ca1e0ca75156a2acc0c28aaa807f012c423862f007e2c8c6338341020e0f040f080d10f5e27bc2e6810502ba26a41eb8aff13ea19941fe84ef00b2011a1fec3fd0b4e018c2bf43c1807e012c591884703c22ed216cc6c308c1032e13c868904e500fe0d6804b108e0e1c1e081e101a2181c3d783c5079600fc1238f8904e602ac09f87cb0b4208745e78f7705b1) (ReplayFast.packedGroup 6 0x94c00d820901fe32fc00181cb0d4e1b443338203030e22f202bc62f0b722d3c7544015878e24e4150857e801b012c31780d501ba003400a859f00f602041eb801708ae2aca00ac0dd01aa18bc02b8c970029015e00680dd01aa191c025803f0c5e00042ff84fb070e33f409f84ef0122178c496846b00ae29d45598e1b041216d46f583e30a8a1bfc37e8de91ef21dcc3308cb680af17fc0488057000213ec3d78e1b0a6214b417084a700b6214c37e8b9c80af13ec070805701090246313819b165100360068c9701ba035402583870c5e024403d81f50d0e180c0e48faf0492043e11882728123003464b80dd01aa18bc00ac1f50982088c042400d81ba0354323804b0c5e0034048859f002a18a40fa84c1024900562cf8cfd0c02203427d83c5070e178c0879047010a29d4009801500b6142c5e1410f801e00dc01985e508de151432f87f48123012c00688430c5e00fc32380d501ba13b4048810f00f61bdc31484d70c0205dc2ba8fb5230a113c7708bfd0bd20732087c4fb0c020384092409189f61804070884300ae0214048857d1e3e1abc21b8da30a79024667e860109f620342f1805701c20f141c3810f0122257c5e4846e821f13ec30080e1010a33f440683c5070e2f9408784370bbe11344ae410f8c0213ec8c2853d027a207c0b140e1806e00cc29f400d81ba035427d804b078a00fc1c3862f10a6203c313800d01c2167c67e9047010a29d4009801500b6180c2c185e30f4e11bc36c8cd7164903861e2810e80af015c02d8f1e801b00347dd40dd81aa012c1e28647007e18bc06e80e1061e214c0c086ff1b7e22941fe87b30fb240b2070c0dd0c5e012c01f80d509f60f141c3813f008e026c277859f19ba0f6468181a5164a0384073d02d07f21b1c22f40dd8c5e037427680e7008d041e30087ab0f662eec3928317049640b206ec0d5009600fc31780dd034e0f141c384ed008e41cc116880d108618040838319037a25a417283fb002e0924103826f06de127c39243198c02167c27d8541103e0f1c23086c7205a368c12590630dc508b62cf810f89f603863bc8852816713ec05983190a8643ec2bc40dd81aa012c1e2803f070e18bc26c84f1078e011c67e810f01ba29d430181e1037a02e41168843129a29a43b48b9b01c20fa46fe8e791ce6103c557422d800213ec42986270bc6461c026846f0f4e196c59283e906a623fa06eccfd09e2011c00084fb01ba214c300817103ea06f405c850b129a1da43ab83e90a7e438c23788d7164905c631486250bc5043e0068209045a1a9c65f40dd8c4e23e206ac647007e012c1c3862f01aa11b406e8c97068a04fc0fa81710f5e1f0c019843d114a043c429434581ba11b402583c50c8e00fc31784d3061e214c08386ff1b7e173445283fd0f561ecc33286cd088505c637f8dbf0302325c1e2813f03ea1ebc5f283e704ee45f40b8820b0fd10c3e3138c0f0f620c3c45283fc861f3f2c6df40dd88da035401f804b0c5e03741878453087a01ec040813f0bbe0f5c0f087af0a0605747da89e6861f037406a862f0f85069e006820907f5037623680d509a6191c025803f0c5e04fc18784450872114465f87130412069c42981810c0a1bfc7c58d970ba611ac5d580dd1565069e28c81a6861f18bc025846d027e0354323803f1bfe0d1409f8cfd070e214c313851914ea14cc1038bb90e260c3c23b85010ee114ce3d78627078a2f8c7dd45198a3226140fa451983c21ebc0318fb489a7035431784ee86430d8c12587e906411136314844c88db18bc27680d4889b063c79483ae87f7297465f40dd83c22ba419e40d58096191c01f862f01ba0fec06a43fd87fa0c82221c20b197d0ff615b822307ad089e1038be6834f189c1e28387197e1c4c1058fbb0d92089c0d3854687f70e1c2dc813f008e113403d8081094e11041eb86ff002e0fec4298ab3114a043a1fdc3c7078a011c226807b0102129c1eb854d0dfe005c281853710a62acc31386c90f5e3ed42c1426b83aa24fc072c0e5115609aa15cc3210d4e08cc1b182b9177609d2072cf4511560a943d040d58c5e039406a80e784461a1a06ac0dd0c5e012c06a8a750b0a135c2dd893d1e82078453481b314790356072809901ba00fc02591410c5e33f42c283c5070e158c2ae856701ce07d4172818f07fa00c46db80d51e520244421836f0bc620941a983fa87fb18bc025803f01ba33f407280e705ca159c2dc8a5d03850fee26b85bb127e22ac0838b09047a127c19c8b9f0e521d1c73f8f0909863c8219ccb09150a45fc5d884d31711070e8288cbe81cf158c8a083c50386438c05c838701ce0134237824b06720f9a073c62f11f2214a072c0dd007e191c02591410c5e16e467e83c5070e011c220807b0102039464b81f501ce043c4298be5183e18241f382b7111a306a087c6270f62160c66187be81cf0e1c58f40e58c5e012c0728a7503c22adc51e84d710fe29a2072c0dd007e18bc2dc804b008e020422685850c8e0e1c2b480e503ea2acc819818f0492215c13c80cb1eba11b4073870109ae210c2dd893d1e7a08f43a9810f0a3108f62dd893f1156305c29940e582ee011c03d838703c23ed462b833d21ba2fe438584d70c6a1464072810f821e39bc73f87c71d01039630883fd0ce62b7206ec04b0c5e0374072813f819e)))) (q (q (ReplayFast.packedGroup 6 0x3fa097c59f219904960cb87b1128d041e002810706ad02ce05989ba821b3d14086410f840e1c4c08780591fd202e45dc411f8a4e3c8a087c0331bd230ca086cf3111d1039649e8f4110d502ce8bf89f080af19fc368400d801a26e201fc0570afd00563088f0280230eac408400f8c4e20d42c1400d80960034123803f0c5e003c008819b1f122f043fc8015019e0eb4123838719fa04fc0fa882f06dd0056008804b001a18bc01f800f03363e2406782470ff20e1c13a83ad079633f409f81f5003a18a44b58bc71b9a214c0c086050d1a24b418640118c5e012c01f800d001e004404d8247070e0eb44088853002a01ce1158bba802b012c3178247070e0eb4408801510a6128c15b8f890166339a00ac1e1192e043c11580148023003402583cb003a0044086908320120eb404d824719ce3e241c382730156127c75e8231044208cc02f80cb007e003c26b862f03ea214c2768c1f00e6167c072407389ae01ca086c62f009600fc006800f0022135c0fa83cb0d5a0074123838710a613b47bb8f750e3a3dbc5dd87c9043e0f9c13a8233046201cc2cf8ee115ad01ce20083e903aa2aba008c04b070e003404d8247075a0f2c00e8bc7001e00fc317862903c2004484180fb021a0d9c087807310a5043e1238387092d01ce41286f51319004602581e10c520e1c006809b048e0eb41e5801d178e003c01f862f00221b7408683670bc6214c7bb882500e504361d682470946214a008c04b0c52003404d83ad0796007400781dd0d5a063c5d783ad070e338438e400f809600343178627001e0434607871b075a091c1c38cfd002220440fa8a070ff10436007804b101e00341d68247070e18bc1e58cfd003a2f1c08681f50c0e1ebc07f81b10f9611ac10f8fae821b012c1c3862f19fa003412383ad079600745e3800f0c4e04340e9810f19d63dec364410f8c4e20d42c1857d219e110421f8684821b0eb41c39083027e07740ca8aee801f012c313800d075a091c1c3862f01360c2c0078c0f10220adc43780cb016700440fa8229047d00461498c96801f012c1c3800d01360c2c4218627101e0eb4123862f079600745e3800f03ea004480482bd1d3e19743318ceb0e0216547c44011a10616543f0400f80960e1c006809b048e0eb41e5801d178e0c2c26b862f09da210c01f81e1001e02cc07d81d30022167c30580ff08de198c36c8073857a1ddc7c44011870e026c12383ad003a2f1c18588430c4e15f43d38e9f002241d47f7807304660392059c24703c20e1c1d6801d178e0c2c31390830fc20774810818f01fe127c305859f0166039676e8ad6801f012c42181e116160034123838701360eb41e5801d178e0c2c26b862f09da189c01f800f219e074c2bd91870b0a3a7c2dd8011127e41d445c8f891fde133c11981d501ca2aa40518a1e801f012c42181e1161600341238ba1070e026c1d683cb003a2f1c26b862f09da189c407803f21061f840ee90cf0132003c172818f075e182c294831d021a1614368826b0b75026e002809b020f1b9427540ff901e193a073c5e90bce2fda070c3a1029d037627d886081ab19f46bf409187f21a8c2bf407390761a4201dc627181d003e31481710bc6003c01d804d182a11ba02dce6f0226382a02ace1f022639f2018c59f01cd00565dd8852801b003400a8104803716ec44d811e802b00340e9804b0c5e005402a83c50c8e00fc1c3801b0062394c0818f29011a043a018c209006209cc13b836313f6214c11286fb0641006e00681d30c5218bc67e801500aa012c1e2838711c6020472981031e521e5c04682731eba2f1c0558e9f078e160a00ac62f009600fc323800d002a016c0828cfd09f60e1c31481e103a6006c2cf8cdd16ba15ec39786af1ca636740308a070f2d006e00d8091219e461a02dc10519fa13ec1e283870c5207840e9805b0b3e15ec5ae80611ca636743cb8f2920ea09cc7ae8007015605ac23c8e9f0a8610d4039405b83a618a467e83c5070e000400d807301220ae402d409180021ec4083885280e7074c0f083c5070e32fc104820b044a41d4190881104f20c5c5dd805b928e214a00dc3c70542461a00ac00d0096191c01f862f002a006a02bc5010f6d00560828015070e394c6ce805710a61bfc02f879680af18a460789fb06c6017c3268df0802b041400a81a719fa0f141c381e11ca605b44c288530302089c24f84a300be3ca200ac5b90029006e317801b001a012c323803f00ae041467e83c5070e18a40f0819709da367483a80732282024436386cd0642204413c819d00b502466ce8e53078a0e1c02f81c302063ca42ac83f9012a37c440885e31776182a039cd9d1ca613b4148866900c20fe42318f290d9a37c4408807300b72eec607885280af0034082804b0c8e006c0d3800d127218bc67e83c5007e0e1c31481e1161241d427684d71ca605b402b8585078e16ec0e1893f12821ad436386cd115621dc02d884317ca2e2c11e858306721df43eb87db05921d1c85a8a2280b7214c4c182071716160c74f824480af394c0d383c5070e0a44334806107f2118c1fd8f290fce07fc10383c0803700fc31785b9001a191c02583870a921364278801505f63f7c02b801b00b607d483a8629025e214c5f290cf0afe15ec3d587b30b922eec392818b20f1016e0f081048037) (q (ReplayFast.packedGroup 6 0x29e1068240802728f4009862f03f2004c05388430bd20c3c30a8639127e3d14006824a8027029c1eb80db0096004c06083e90802104441f85e90c2a18e44a4887d1542073656b8a55039a2a42208c395035a00ec1458eb88803036c1eb80c1107e17a430a8639129221f4550839d15ae369c53f43e98bd2185431c8217927e22ac1f340c18bd218541f440138bd2029c06d86150c7224fc48883d7009618bc060883f042e004c0fb40c18096029c1eb862f10ba0a0c38c80c103ed0f5e06d861507ae210c2f483e98c7224fc7a2824a87af210c30a804b01b607ac20086990bd2185431c893f11560e1c1eb8a9514562a0c1d08b9f07d2053a200c5e901b618e449f88ab127a24541c3804b0076277c38683d714562a0c23384c9173e0fa606f80990fc10f5e6af8a2686b7295c27b8a28814f18bc1f481f915b60f5c1f4804b014e0d6a1fec3231b0e29221adca5515420dcc3918351843a2a420bcc7231521029e1eb893d1e7a12e43be91130e1a3d0436f80df1a5e05dc4a4887d07d2012c317824716b63eb41ad835117e6029c20083fd018a05947b481791776139c1fc85a70afd10062808c8a87fb289c5508a911a4e3392053c3d7127a3d0436f80df00963cf4889870d1f5a0d445ad84b91a5e013c49f8f450bd2152405380c51ed21b941fdcad91d0a2a821f4cadb07d217a413489b887d32b6c1eb893d009624fc45583ad1b56091c0f583e794aa13dc51343d78c2a17a406d863882f336ac14782310269029e49e8f411a5e24fc7a288ab0d3617a41eb8a1d154a2a1c0bc80a687af252443e893f1e8a24f44138a9514560dd439143c598e624f209fc3b31dc503061c880c51ed20f143804013872a18241dd8627101e06b412380c51ed2030437a8165078a04fc2ee833d0dca207c0eb846508de2f7c23f901b002603cc1e68fb504623ff4007851502690f161c88247018a032a0b2c24708e9057e0b2815f078303cc07b8018875f0ebc07980f71ddd0ebe8c1821f1ddd0d9e1d981ad0722091c062890d1022032c641434584523eba10ac42b059211d20d3c3b30c0636ac1aa824d04523ebc0d381c881830e4c1dd8247140a0d142e7800506ae1b940608f390e4a0c4c10a875910dd0d161dd824711ee3afc79c80c1042a1c7a10bc3b3048e00ec42e871b0726060c07b85f10616204415b821686732ce48bf8b4282e30e0c2f4878a809705c4531804b001a05c44d88299149d08261c08b50809705c4531820902e2012c19c85eb17fe210c600433982e2012c19c81e514710ce61d280db139108260b8804b14c608242f68dc7147207845104209874e1c5406d86d2833b1c5426a86d282e3036c104833906ce06740528a6d0bd205c20cec36706720674104804b068a27aa1b3c339033a00345224339809608240ce833905320d860068a5486a7295c2c88a5086730ce44de83458b36258c30a89a303c2268219cc00d134906760ce804b03ca28f20cec19d14d108663b781690431092e52a893315b1085e8508bbb04f209dc1258f29042e199218ecafd09ee2daa18cc16102d20062104c0db04110c0e8c08964844f458c52d420986320c0c18e804b060600342f481e1044e184c1048638844f089c5d64209927e22ac49e8f3d04122dbc113432194de21ac521431986060c6418ec31d127a1844171431d9e7a3d04534886b16de290a18cc1e500950c5e8588ab10b222aaa187c4db13710c0e421804a85f7135c50742e787422652172c5ff12ad0b8e2f4893a802b134400a420189ae0802170c4d717210b26173836084cb161c13242bd87561fca038c02100e10ae60068acc80bb01747d1409b8216026a08ac039022909661bf825882af0e0c0ab42a186ea1042148c39d05c509ce1dc830284df0e64548426b9a8a2852122c5eb06ee12ca11ec5ed06ea12ca025c0db0095029e328872b013b0a9429180a7013a1b9c375886c834f192c05f404b957629a40d3804b0bd203b47a1404b809628f2116c249049611ba101c207095d069e52f804b153628d40cec5e903170e944e4417192c624cc37685c31225012e55d804b02e20674522818b14d906760258aa102e2067414b829b03be2692025caa102e2012c0cec19d034e080c11641a7833a152411e85e9143229bc53681a90c22119c403904920d624ec3878711127a24fc47388ab1e8a1cb479a8e85182204ec375850f034d08fe1c5810c847b0e6c2f48611151e24ec5708a2d127e25241bb88ab1e8a21f479a901f1d0a30441e1814901321b9439e82c911fa2a120cec19d041608b65228a190b3629b2105c29714a906762f48611127624f449f8949122a21f40ce8a6915220b2c5138a7f07160e6c1ba83c315b207fe191810c82e305c4550820b0096077c0ff8a6315820a5c2df89dc844f26fc14c8a5a841705c455081ff14c6288456085ed1401082652284f71431080e2f48a8f052e296a0ffc171154229a42f48a8f15b505c60b88aba839b0dcc87041718bd2184449d893d122a06744a4887d02e220fc0e1caa115222b5c6a28a26834f232448e40b5877a030405a812312bd06763148c0f192e1c340ce417183be05c2025c1df009506963198b6e833b037c00a419b94ae29e4524418b8c22258a0c3cc670eca19920b8c00d13d2003455086411ce1058e4e7833c80af1a8402b413f978e) (ReplayFast.packedGroup 6 0x418a0c6c18d12a5073619a88c2836f0aa40e68adb0416077c5138ad70bda1a94124876100262a44566847d132e22ac0db41cd839a2b6a299c76709fe05842749156839b0aa40e6852f83be289a0e6c20b15b2184c1ba838b07361c540e643cf8bfe17120e6c1cd079d14b61df8bf28a531c24285852a86db1e0c1b645198bda179c58842a9979a26e212dc2a9100108ee2fc88050bee08ec12d8c8e8a2b16b4287c3d9206211a42538cf905c913c63728ae680ff129c80283e122a501e603f8079003113ae09e906889cf0e4c3b68d2b05e21b9400280aa89c303cc8c144d9871e1db4695848f09a603e41b444d38d5241544374369893e08dc1c7888f113e0da2267c08309c604d2257c4af1f0113263b68cdc895f18143b6816907c63a2a251d0c310b511e631586f30df211e47cc886f103e3d9224fc49f0de61be435e81d70eb225ea24fc60520ca1fdc393876b0e36145a24bc7690e9511fe37c8ff486d3123c1dd8605101a0ab414a836306d2088448c902d09fa229c32b8545106e071a23cc6f30df21ea223bc6f90e4d11d61b182b5190501ce12383bb0726060c09180f717ea3da4408807288e7075c4bd446f8e8a0df4336446d942a05fc50d444d8f1a2a4a211c3830702285a20dc20b1541105e50d878d14490fee6f38838825314bc09440af870602ba0a0cd3702810b1e6e38a188543081c7ae8bb90abe37a20ffcddf04e107365b381ff132d026e04d8ad4820f050c251409b8136213c04d81071082212c5508adb073e295455d8ad7039a289c14b84e114d20ca41a841cd95422b6c52a81cd052e29a20e6caa115ae078c51e81cd1e7a12e43c28350839b23b410e81cc84eb0c9450d4107820e026c5508a69053626e423788410387371c56d41078386026c0838abb154226e413a884b15ad09d61c9884115b60e7c123880d04ea0b1c51381e3147a0874548878519dd09d6195832914fe04fc54841c38136212c0f381ed10822b6c0e18a3c84071e145db41c395ae08745488ddf038501360268134805b40bc35b802c8273287454e815314e502a65e689a681372b5455d809b0272080c56c40a5815202940518a16840729542cd81ef144d02a64d080a9134904e655d81f115b207bc4dc8a2718ee22a47a0813903d307a451e41399372212456d8d83120229a204dcad915aa026c55d400b8272002a09dc3231071026e13a8aa10136080c09d846e82fb1d1419582a08277026c20d839d035621142fa8377100a07b456b8a27082e29fc158842311da23bc7a088ab1e8a06e40dd83fb1c0e11cc56283d5159a186c47381cf03a204ec0be800a88470e2c1bb83c30646185c1038422840709d4550809b08de026c20d85f50405106e52a859b073307b4513420383da289c4228ad70386105c477820314fd026e04d8aba84f706b41c8830a8137203c4dc829d14aa09ec54883b7108a2b5c04d8a3d179a06bc0f188cd144e29fc6bb8b7481370a7452a85f5082e29fc158809b1ea62f3213dc80f04f628f45e68399053a29540f18a2701460b1c5aa83250dca1ef453f427b84f6211456b427b873217d41bb832921c23d4420d88ed158a1cf43a28f4114fe1f7c56685fb058e059c513427595b609ec55d8aa115aa11b454881ed13720a7452a839104ea078c51e427595b22a8414e8a5506ee17d4578829b07f629a4372824704ea081c226889088db07b423a427b95b609ec5508ad508da11d64dc829b043a29a2236c46d08df079c51e446d843a371c534445382ee167213dcabb15b609ec55089b915b2289c548839f05360a7405182c714d229545aa8325048e1b940948a7e84f709ec0f38ad484f72aec51e827b08a1113e2278ae088a328f42178ada889f2d9454a442f95222d94566427b84f62a4456c8adb0bea2a8451383770b3610bc6e38af114aa02645348b5307f509ee56d8a9115b22b545508a2714fe09ec192885e889b3d0447682cb14fd0fd62f58e8487e70fcc1fa886c888b1e7c44786ad056206bc1db880f117d110e695876d0db60bc40558fbe87bb0e843c383dc88833e941644337866e2dca21cc9cf039110de787887286c30e4c1b043e9828608da116c4f30bc608b413c86e5103e0fa4812442b877a06bc4078a0501f22334599823686c30ac459283608823004c56643e9879a151204ec3f507e602721dac2b1066a27020c5c4d103150d8615883350c2e08948c0424985620ed40d784a304920e2c5928360836f0d0c0db43df90ee27120dbc207177206dc17a4361866e1d8457f8d370e2e064c7ec42e38bee0ddc578830704ae148a10bc26f0785004e0098aba83133d8c4c38f411a5e062436f40b5996216ea025ca4f136245645104013816a012c009829d1371004e025800d00261844171893f11560f9c0f08aa0816b0d84025c0db0026077c10b804b00260ee407c8c9703ca077c6518177031e06541f4862f016a4354386861108ce0b8c49e893f1292245443e84c507de104441f83df026a08c43a743df8f3a0ee407c8ca321aa02d40c786290266139c2d386cf20c639a422f885707be21ba208c0f9192e077c0f281c28803079455043e98bd20fa420082178c22085c1714401848e3eb4850870d1eba41245428309152d0fa62f48aa7150e28743088c2905c61c3449f8fad115613dc52543d7835e325c060c2890579))) (q (ReplayFast.packedGroup 6 0x182c6358a2681cb28f430781b3089e3d042f5893d019b055431c407b855e043453481b700f60394066422582e615d2066c62f10a60ccc15883850a9218bc112876d1a5620a4178868916da0c84066870508f6198c3da432186660ac41d584e6844b15241d58333044a07ac51e82df064224f4132840314450c8619982b107563d044008320844b0ac451e8499127a09941128ac5144e0ed42fb44999e82200440589be84471f4424c40e5855e0434307854914d206dc4218223147a05cc072846d9d9a18da111c1eb04450fd61258aba844717dc1118a3c87bb18dc2dd85eb0c15088e49e8f41101626e203dc1b714d20434157822300f50cde19b8a3a80f701ec0f58a3d144e17b4187858d15262d9456f430f874a095a03dc549033e183c3178a3d03663d0449e8265066e254c1128a27061e12b403d85f6861f17a41878638844b152476684028447180c157810d0a9229a40db8843044a06d451e83a5044614240f583f502fe3b347dc422383d6088a112c2af021a29a40db81eb147a0e94111850907ea1f7c0bf8f41127a08942ba85bd0bd618c41ee8adc87eb2a4c54a8a1b0b1a17ac1fa42238a920b7c1118b131f7224fc236817f1e8a177454a460b89ae26f217dc1b5044a42ec17d4603855e043453481b71086180a2bac225099a183c2a490bb0c6e2b742ba8a288c0728f40d98f41127a17de0aa82258c1e3aac31c85eb15b9088e132860f0a920b7c31b85eb159106ce3ef81b31355033619982b10bfe0e144068d2b0eda123c37988291a6e0bc40b08b6d0446089400c8dcf08d618b4465407b90e603340b388731a561db41e586f3093612843bf85430b6e0f1c03d44138702104a2a6ca8716ca2a9a285c38d11250abe108810d14d206dc31782af03ed10de51a87df150d0abe3178437147a0e9456285e70b0e0aba256ca8b16ca2b0220dc5e70b0e095a19bca8d16ca2b2a12bcfb902fe2a42108c41b14d104360868acc838745a427b410d821a14fc10881c314d109465628a271bca2b5a0e1c1c3002607ac12880c906ae03b412b85eb0c4e004c1d291b50b0a12b427d85ff125a0cda256c615074a0744513817515890cde27d86270ef6075c2a68cea84a3095c0098847108609442ff84fb01da17ac1d2861503a246d445a8585015e289a12bc84315b109461d28b1315b209441a982ae84a303b41d2861503a23d042fb8a268423043453481b7066e18bc0fa8251042232ec12b84ad1b8e26fa256c15510fd0cde31781f50a16213412884ad0bce0cda256c4ad0a5209a45cb44ad874a0aba1d8cd0705ba3372128c00d002618bc0fa8cfd0c4e0ec440783a50c2a0e1430184fb19aa21cc0b3846904a212347168d07120e3eac3b782010b0a075c33285bb19d61aac49e84ad001d180e42188470c0617ac1d280ed236a053c26b87088c070e9430a80ed03a23d0449e8c0507fe2b72104c9d5139a274430882088a7f06dc51e441396962d445a0418b8bd2062a1fac3830c2a46d47dc86371f2e002a0bac38302e9095e2f585e71b8e302a11ac5ed0bce2b8a086cacd002606dc5348257154228f411a83f5083621ac7a088ed15b220e4191838b10d6043445a43f58d4a106a11ac1b714d2095c5508a3d046a0fd40638413083514b62f5852c88272b6443588b51e823d14476841310721cf41918bb88a5b179c60243f5801a190211accbb071a319c53481b70c5e1d8441f86570df21bcc33289f503f208d419b85e701da3b9a19bcdc7180d08d62c28b4f09c60fe43618461046a200a197c52d162d0bae2f685e7161d095e0db8a690c063b2451e841b159a03144398257065e21ac45a8f4515b22b141758ad6865f031443983a513323bb4157c0ed2369095e00980c50a7d091626b89d282f70cdc581404f873a0ddc30a81ab0bd620142c38265048a3ee449e893f02fe05ec7a2832f08260fd446e873f04ae0aba005c04f001606e2304c8e103f101ee363807b08b9180e14281b794d206dc53f43f187e23c122fdc9ff1fce223a0e6c93f04c906de0db8401039917d61078e3c8bbf0a9429180991719170e56c8ad7144e2b1426b86ba839b170c2ef8843079607340f0838502aa0ae456c860f0bd618e449f810d821a289a2f8c639053324fc45583e6839b078442389b9053226140e68acd0c2216342f242998532295a03fc80f19aa1e9c0eb846b00fe1dbc66c80d287cf0f9c55d45e5944e45b452a45df836e2a821b6c58d06d9170e2e181b71542078451345c38b8606dc200454b88ce234c2a584c48bbb2a4c6f28a8c8b9f11f454345c38bda170c4df83a70b8b1c540aa86d28b8716fc56d45b594b231dc52745958b0e2b2a2c1cacd0c1e27b48b689bc8aeb16145bc45638ce21bc20dbc1b714fd15661f183e115d5153639086ab0af1151e4a98161028a455a0dbc1b714d114be49f840c86c317b420642a989aa41c20dbc2a9036e0d84297452d8b1a28921b0c52d077a06bc2a3854d0ab20d84105455f89ee294a2acc0130abe15643078acc8abf004c7654559873614e411e45478a9a151c10545358c0a14d22a6c7c1077e2eca296c7c10a59111635c8ae0836f11140db4547819214fe37f8bd0888b111429bc83f15ad14d63b68d2b09f6071c7cf4445877e18bc105885d088a261207ac4e307a503c627180f501e225f45bd4249920a) (q (ReplayFast.packedGroup 6 0x123c4b286f30619008e15f807b077201ac0ee85c7003e152419f821d046e1ee4317885303c20e1423885b305be05542dd893f11560bf41b182b5052a43a4110821f0e1a3dd4641906505b60b7418f802f0472071414f80991c7217b484c84070242008c22483190c2d00be18f8cbf0da2101c02484470c2e0c6401782a686333c042aa8ea485fb0afc03d83b903ba17542e385d1003e152410e82370f7218bc42981af19c20dbc1108ff506061be47aa429f8a920b7c2dd893d1e7a0bf457e893115f107162e98b291f161124277406b867e0afc03d81e1003a0e1400f8549077206bc317821d0be6236c0a181c501a633842fa829f10861c0c71b85d9061e223c44f86b100d60bca187c96d20ee21ba14fc5f5077206bc42987b9101a1db41b788a704423d520e2c01f0a920b7c15f807b02ee0cfc0f0801d0c1e071403ac843162601d431b41c5803e152416f860f02aa16ec49e8927053e07144d989bb0aae26fa14fc54905be16ec49e89271e7a183c14f82fd88fa28b214fcaf715fa155c57c41c58a920b7c2dd893d124e183c8b18a5114b6155c52b4091877206bc670918105e5021e19f83850b9600aa03fc2a52132278a00fc30f03ca104456682b9061e0afc03d862f03c2007c0488087038a17fc27d8629035e214c07f8469067e074c4a389530f5a1e9c03f896b0d260be2077c4fb035e17fc07f84690ab1021e00f830f070a0afc03d862f010e03bc42985ff09f60ee465181af01fe11ac4af816903660f8c7cf83590ede1d6c102c86f111d021e187801f03c20ae404341c583c2021e3018155010d024600f830f070a078415f807b0c5e024427780ef89f60ee431481af0b3e0ec466e877b19c21d6c33286b105f9024615c84cd0c06021e2dd8075927e3d1401fc5c3137a2b5c4d984231c0d0086235895e803f06bc31482bf00f60c3c15c801f004203ec07e8087101a0f5c421838503c2180c0aa85bb127a245403a83cb007e074c86785dc807f074c3088629057e01ec06f8605101a03bc048803f07de43ec26584c70e1a11941568487094a460466c896a81df074c15f807b01fa03ec06f86290bba00ac1f78081098e0064232848680eb06bc31482bf00f60c3c15c801f004203ec07e80870c5e01d42dc4087901a0c6429a4075857e01ec18782b9003e00844068385077206bc1e580750d9a1b1c1498289055a208203ac0fd01f60ee40d7802b010201461448f80805703f407d83b9035e17da010c1af0c52203415f807b0772328c1eb884303c218bc1e58021005601d418b82011cf601447ff8f05098625e478a40518402433c0284075901a13ec66a876d1a56122c8684051862e39ec2dd8d9b1b3e3c1449e84bb0c22130c78a8f7720f615e477084f30a32239a015cca30c0a203431481af21c616e4235853502d2257a010c3cb057e01ec40683d710860e140f084c90042014401582390c06101c1dc845b07b6257c1268d1f094208cc0aa80499cf638740018f1300920712028c62907960ee46518605108620340d7856d07f2178c235846912be1c748c0820d13022e0a015c603080e0afc03d83b9194606bc4bb846112be40cc1269183120e1c3483d82310046043426b90c11c4a0e8c4f840239e32000c7708f111d261a5c015866f040900861dc8ca30c0a20340d7856721c615a42ae846b08d2257c1ed808108ba1b3436383030cc9007e31784ef0a120c3c1e584e7057e01ec1dc8ca3032a210c1c281e108e20ae420384c90c0601447ea844708aa182c3638021003e03ba010c81f0de6260438e8294803f184426685bb127e22ac49e89151e7a139c15f807b07720c3c3028843070a0784314847105720efc0d7827f20ca3fd430b82ad08d2462c67084bb095613cc16e8099093243040438075003e00840118e88810f310c61f8fa080eb12ec03a8881110a412c82f90910c360a7a028c2b9061e0e140f08843057e01ec28484c9099a180c20384e7077211c41df81cb04fe182c65f8449087a02044af8087049a347c04c849b00a203be7418e75184a3982028c6170c2216ec49f88ab127a245479e82b90932430402884bb01de225c44a88d112120a7c1fb861ba1321a7c4e546179de63c346128eba8c17181440683b9035e08344af824d1a3e0dbc24d857585b64192273c30f03c20ae42734509861e203442182b90a120e1415f807b07ae0f2c2ba46038e120d4c8b182268aeb0afc03d80fb216e18a415f807b01fa18bc277857501f60ee40d785dd087a17de1208289041a3e022eec6290af615fc2808c528aeb02447ea803f807e15ea284c1e109cf16144dc84998c2217920adc3b9035e091c1c58cfb0192241c0ad444f892a33e21dac247071624ba187c62f10ba0c3c56643378c0a41943fb876b0eb246044378b92864300dc252406580ca17ea187c2bf00f618bc009849f10b50abe1268d1e844f2b3c51441b389f6348a086ca11044e2c6a073c3b9118227bc4b58d1712bd03962a482df0b7a17a4073882b151501ee0db8a69021a0abc03d884701ca21340d981eb070a28f456c8adb02f6289a0d9c60f03d605cc0d98a3d089e0c3c51385850b160c8407a84ad02e23d04199c7df15210c8655a8b65151106ce19b8587061e28f2072c8470682183c4268a3d01ca0eac1588499115224f41328ac5140612fc0a481730c72) (ReplayFast.packedGroup 6 0x1ec01b862f03ca2164302807521d20ee425186f901f211d4379801f0ec20e3c0ef886705e234dc0b680870b6241840738231155e40bc2c5891681cf1f943628ddb0cc9021e27186cf010607042674075857e01ec1dc862f006e079442c880d035e0e3c30284a30df203e423a836f049a1bcc00f81df18ce328c4fa895f1eaa063c4a580c306461ffc3fe8075219e418c043813509262d3c8178a1f1532340455a4087818604cc190407580f20fe44b34037857e01ec10e803680cb292423e8a5a80c7173c5534037803e0afc03d862f006e211c0fd806313de0e3440783b901f603f44e78075128a107c146888e80c70afc03d862f003e00dc42381fb01ce2b344f7838d02aa021c03188b909de01ac83789b880c7039c11b806507720e340d7880f01220dbc67086070c561b3c0c38c37029a018c0a281c9224a11620c3c6cf06861e6c1458b60810f0ee40d7880f01220dbc145897280d7161c2c58aaa806f007c15f807b0c5e00dc0f089ef10b21d84035808181f603f41a18fe880d718bc0f08859003e27bc15f807b1a2e0d0c0404037806e183c00f82bf00f618bc0fd8b23109a02141ee893d1e7a01aa042c587158901ae035860f0bc902063b0821f1fd100de00f82bf00f618bc56680e703f60d0401b80fd03a6020404287dd0fca099c043408581fa0d040c38087219e08c404280331fe615fa0c3c7fb176902060e980fd01f618bc07381fb06820e141dc81af030e1f743f28087010225146708238830f169c314857d04c2176c4b586cf010200aa01bc01f0c5e0afc03d8acd01ce07ec1a0862905720ee40d78ca3032a08040de8001006e1f74133862f057e01ec00f82b9159a08041dc8ca3032a06f407381fb035e18a400080370fca2d3c0c340378682319c01b88030d8a1b2c7aa8c830466433c17a857909d643e45af41bd8c5e0afc03d801f05722b3410083b91946063c07381fb068218a40d786cf038a2b340aa862f057e01ec00f82b904021b3c1dc80e703f621345898341070a319c4fe8803037a02044af91830e1a2ef456d4201857e01ec1dc8ca3032a007c31780e703f60d042c285a70fe21fec1338187857e01ec073801f0c5e07ec4268b13077232fc10683c912be0abc2778201013216ec2c7893f143e30745264037909a0e1463387650fde113c11081871eaa24647ee82db120a32fc2bc80851c7200dc5af4267810a00d601a8c26847332bc4fa41c58fba15dc2b781c5010205b411882f4838b32fc22f8461000e124413341bd877206bc65f8221000e03667e28918818341f42268ade80ff0d8c2fa8f5480eb27bc7c2403f82aa16ec01f893e80c7181c0a68c370392051424440578d8e1b343324051836a036c2f8403f807a008c513403d9156430403f89c6804724fc455893d1e7a17b489e82a516d211f45c3401f804618bc631801f0a920afc03d83b9007e078442e885b177e18ac0ef805101f603f410e85fb139e058c27690ab01ae00f402b876d1a561e642a1847b09fa16dc3dd845d1e96223a02bc2e10c5e16cc16f83ed1c3a015c35b865280a3077c5df838d077206bc11b809106de093410e854f00c6058a01fc0230c5e318c00f8549057e01ec01f885d10b62ab41c783b9035e08dc0488ce106de01d40248335045e253c5994049871e110c4aa403f804618bc631801f0a9206bc15f807b067e00740f280d905c201240e984ed0182014442182fb0e0e24fc4558f45007e254c4b5820d0006391c50b85b51349014631784ed05c2214c3dc80510eda254c17c896a80a3036431785b305be3b6c7228f191d5202941828a8a8093008c15f807b067e0794170801d003e1524024884300a1048643784fd061d0126317885303ca0ee419f801d070a18bc27680491a56125423d87050e3a17d41b18b828093036431785b305be0122048c2b107d1014614c82fa80932f4c72280a51361008e15f807b0c5e008c02480fd01f603e442e838f18c60ee40d781fb13de0142024c2bf00f618bc011885d10b60874302838f003e15241dc81af046e050c670807520ca1be402484d306d10126317802310ba0afc03d885b035e0ee41c7801f0a92087411b814319c201d402485b305be07140ef8091037a05340904091871e02420e2c01f0a9218bc011885d057e01ec42d81af07720e3c10e82370286338403a85f3009240cc048c22f05ed012615f807b0c5e008c42e885b0c560e3c631801f0a920ee4024823701be03e407d80fd03f6273c4f78eef1fd2251404c876d01220b7c350802b00d226e40aa801a8093074c00f8549057e01ec317802310ba216c10e838f077206bc0a18ce100ea0bcc02484d91325012600f8549057e01ec317802310ba216c10e83b902860e3c0d78ce100ea0bcc0a685f30b660b7c02481df037a04866ff89b880eb08848c04049871e40cc4c583368047008c02483850c5e318c00f8549057e01ec0d7833f00ea254c4b58169041a0be410c8de905de1d6c3b6885310de1cdc447407580460afc03d833f03c2007407c801f0c1e152416f8075003e15243178023057e01ec0ed81af18c60e141dc88530c0a0a24483836f0a0e11a4110847f0cc901ae508847d13e101260e9802383ca008a017c3851f020af42f94023870a007c2a482bf00f60ee4317806b046e077410e88530f721744011876d1a56))))) (q (q (q (ReplayFast.packedGroup 6 0x18bc6318853003e06b44f79009005e00f47ac8529172e1b7c13488bb1522179c4ce8732807b0afc03d8001004618bc00f81ad18c627bc804802f01be05542dd893d1e8226e401c86df147628fc5ea8a328073290c4488a96806b20c41d18a90805f0e1402f8fa5027d00ae2f38ac4804718bc42982bf00f6007c4f78d1700460ab419f821f044246047f44023857e01ec00f8d1713de18bc63183ad0005007e0008eb680070a2c10f8f848003007c00082bf00f6000c01580130c5e008c07c842b19f606bc2908247164600ba011cb23035e091c3b383b90c5e008c07d80fd006a0b540fd84c11ed500d607e80fb03f613047f440238686004c591862f03f609f40118cc080570afc03d801f00022c8c001862f0f46056c0fd401d8bda17a45104001803a007c00081df0822183c01a80db107e00aa01ac01d057e01ec00f80010006077c208860f01f21d9c1dc80511a56125423d87051f7a1a245048343130100ce456893e805b40bc01686b70816192200ec01f06860afc03d801f0006000400e80f90ece0ee43178033007a00d411b88db0c56203c1dc876701f200cc00e85ff035e087c00c84ff02c2151c71687930a8a2e9c28f8039026900d601a81e510b100f607c818d045200de0de8018806b0ee43b380f9006606bc406838f1a56123c040847500960dba019c5ff07c605a410c81a1006a151427e8c82803b16840d9818e800300cc000801305c22b34307802b00020b84019801f03c22a841a1800310e634cc0098acd0c1e06d400f8767057e01ec1dc8cc1202e33647f480912306314400e4001803e18bc15f807b000600cc000834313de32ec0f0876704be33044b5802381222162000c62f03f6007c0018767057e01ec1c28341010200dc00f8003070a0afc03d8341010218bc0248001159a183c42385ff00661d9c035807506c617442e982731eea3df471b809902aa05cc01f86390b0a162c49f853d007a0f640118a1e81030acc2994075809201ac0a1848280d701243b383b9035e0bcc17880598592012e1268021843e0062000c767077206bc31485a11416151c000896b00423352024c76707c624ac0b48cd90b5a13bc87b4037870a0ee40d782b1045220a41788d37088100d61f1816919b23482019c003003e20fc6958767057e01ec0198873006a11ec82e8fbd06860be43bf824f04e500d60b38d2b071e1d9c1dc848f13de1444040847509d100ce317801f109a07ea015c1b50be1007600e8a5a80070afc03d80030066007c01581af048e03e467d8521002610ac591862f005f00d442c402b857e01ec00180f9005e28240198013003e0874015803587721ab40d7880d071e0dbc0a1809103ba1c742e38495218500be15f807b049e000c07c8033003e0ee43178343005e2604107870500560d8c0d790c30c32171c02481dc805f07943b0803710b100ae30881df00a10076560896315c1000e019801f0686004c15f807b077206bc31784ed000600ac123838b003a081c7ae8f3900b2241c71c88f50d9e088445b86e10fda043c35f402b800600cc00986110c5e0b8400f8343057e01ec02c802b006a00bc423803901f63fa40fd4039843a08dc118814d05e900be00f8343000600cc1708611007200ac01a82bf00f6016431784ed00d603ec8558fe90096029463c802f03f501ae00f82bf00f60ee40018039068600cc1708611005600d4317829507a23ddc7ba8231005e320c17a8859071e18640d8816c805700cc00f82bf00f61cf43b081b50c7224f449f8f3d1e8a087401540398066007c1a182e10c2200e44c08231000500e615f807b049e00cc00f873d0ec21e3c0da8639127a24fc79e8f45005700dc0198013159a06d403281d5214a078403a40038066007c1a182bf00f60ee40d780d90056091c1038bb90fda000c35f80b9007203f47b5402b857e01ec0d783b9003e00cc00982e10c5e13b406c8343044200ac001915d202e035c36790190ff62b340358ef71c3a3c14722840f023226ba06bc2bf00f6007c1a182210066004c015800322ba18bc276824121d6051422e8aae805f00cc1708013003e06bc0f0884d057a2b340258085014a00fa001c2bf00f606bc1dc801f0066004c31780d9052a087410f83d1000608dc46d802f0be63e140fd4003857e01ec00991910c5e13b417083431d66035c3679019046616c44dc82f500062564023906f084a045206bc241100643ac49b402b857e01ec0d783b9003e00cc31784ed01b20d0c1aa836b049e06844c0820f01ae25ac073802a81af0afc03d801f068606bc1dc803301b2068406b40d9868608843b287610eaa199440980d90fde09020eac013159a183c0da8639127e3d1485289bd053a2a9206bc247049a035c02389b881b31d5417480d8838b17ac43a881683831724815418f81f20ee46518195031e257c0dec97d055d029e03e80a683430d8c1aa8d36826f18dc3098ada80eb160c51540378eca1d543ee820480670afc03d821d03420afc03d803701f201d411b801f107e056c0ef83b9092a1c0c09b803283430afc03d80750fee00dc07c823703be007c0de87ef0d8a1b2c073866518ce06820dec0f9046e00cc12a888f10de1d546338ddb0343087c0d0403386862e9c3cd80332065061e79e847d1519051626a81d4810f01bc31b85ed160101d600f8343057e) (q (ReplayFast.packedGroup 6 0x318c42d8853070a0eb40f583cb0c0a007c110803900760ab46d187b70e6a1c9c15a86e50079008e15f807b043a000c15f807b004e008c000862f033e012442e838503d60f2c589840d127e22ac7a2802d041e087c02680a70f3604b40998051024e0abc4a282f080a323ec34584a6809b344c0a4804d04a228aa026cb1318d606e41bf8a58805b18bc15f807b0002000c0118027033e012442e83cb03d60e141dd85b318c6087c1109191009a01b401680f30256049c1448f81014e2bb4368404d857e01ec8c88221043e0004589840d127e3d144918003033e18bc2d98099018602dc098812d12fa467c4a28919009a14140a3814900a21b441f5825102222c1a028c2bf00f6464410f8b1308c245dc11983cd05e21cf428e8a22805b088410f862f0b66133c157806d0da2029c7c083eb049e1c0c2538133005a2aba026c8ab096a426452c404987760e3c421801f03ee06b44f780c7075e21bc483824d043e058a013c2bf00f6087401380230f7218bc429801f10b60f2c00181eb057e01ec1d6838518c600ec11086d08077007c302803904420ab43329181056a0c0c0a082f2804f012401187b90c5e214c00f860510b60f2c00182bf00f60eb41c28c63014e009c0938077010604b415783eb00a1009e0538241043e08848cf802709c200ea024c0230f7218bc429801f10b60f2c00182bf00f60eb41c28c6309c604c409582af043e01b4026803b814e00644a28f81044233847aa85050605008e3178c6300060afc03d8023093e21741c28069007629f414581910332012409f4069857e01ec011862f093e217402983cb000607ac1c2862718c6000403485b900d61b44340867d0d06344c15988831a763f4c4be81be80d7014c0f583850c4e127c0538057024e01dc0969155055e251400c85030af215ec4418cbc80d30afc03d80230c5e127c42e8053000607ac58983cb18c6000404180570d9a01a41b182b5214e21bc332823317063f7417a80df0dca05240358615236a18dc1a483a1127e22ac7a281b910362bea035cb1315ca29041c1830080d30afc03d80030c5e318c011849f10ba0f2c04180570d9a138c02981eb16260e1431383bb00be198c3d3850108e6239439e806b0afa15e40bb843500d2129a035c2bf00f6000c3178c630046127c42e83cb0106015c36683bb070a014c02f866308e61cf43d38ceb11ca140427181eb162610fc225800f094e05dc034c099007e18547dc863706920e8449f88ab1e8a06ec40c8afa80bf1dc448c89d91d5e0bc202bc3850776029c3cd821f233e015c15a894510de138202bc053077624641b787a7051633aa029c71b0f5a33aa011c2bf00f60874011404992fa01b2011c62f10a6007c0248023009b1a9c3684023857e01ec317885b00060f2c011804910a6007c1c280a707d601340938077025a04cc1578051894e251447d823105e101363178853003e0afc03d885b0796029c1f5860503d60eb41c28c630002433c65f802d043e08848cf802709c20ab44a280192302199417985030e76220c2bd877d0c1a021c49e8f3d167a12e455a4049804618bc429801f0c0a216c1e58003057e01ec1d6838518c6138c041822100720ab47fa91810cca1b944bd82b50a0200f600282f10466118c2308571038d00e611084e31eee3ef438e8f5508d218ec25483db016e087c8cf8f80804f3ddc7de85751231008e001862f0b72138c429801f0c0a216c1e581eb057e01ec1d6838518c60004041822100460ab47fa91810cca1b9415a873b000a158446587ab0efa013406f8027007218fc5654039846a0ce45a340278bce009c31f91b5006b0e8454b4027881201bc49e8f3d169642cc59d4023810608842718f771f7a1c747aa84690c76258404783db016e090410f88891f01007e32c865b08ed006e011893c80070afc03d80030c5e00040fc8cfd03ea21cc0b38c63070a0eb41e5801b10a6007c05d89ef043e00644a9821d033d007e2ff84fb0c4e03fc71684690ede1d6c0eb886f19d5006e43980bb13de34ac3b6848f13823fa402f84748007007c15f807b0c5e00040fc8843043a000c7ac870909ae038c29680e11521000e0008003159a18bc00f81f91086009c06f8039006a006a01cc89d007a41147eb4035823a16ec49e8f41066600fa013c0010006067c31781f513de007c0fc83cb10860e1415f807b1a2e087c4a28019139e3fa40a3873113b1000e00f86270a9218bc00081f50c0e07e41e58843070a33f415f807b0776203c028800301be231c10f87e3052613d47e3890706de072449082c905ba084c01380690037006c44e803d006a46d200dc01b02aa18542dd893d1e8200e200dc2450092006c1318b2a804f090420380571fba1b94013806b0c22227401e8637236a24fc1a483a11e8a206c4f940279c1a389c7028e191bf23824714869d00a6009c3228fe480d704647208e4f1c6a01c471d40498c2201245978b2d164e1d0c0e24051803e189c317800103ea181c67e82bf00f6000c10f82931f8e406c2ad80fe8007007c313862f000207d44f781f90796210c1c282bf00f60eec4078d17043e000c4e78945197a406a024c413169900fe0008a3c807b08244eb403983a200d61d08a90803f0004317801f03f100be15f821d00f5008e7a08f3d137200d401c401f8046037c00082bf00f6) (ReplayFast.packedGroup 6 0x289c0d481bb037235ac04c81490242014c566412194d2022631c839b022a2b62029c61101b618e44a4887d127e244449e883f0112014c531408986e2044456b405387261844315880f035e29ac5328da708ce18041a6822d11cd009600980531599005600e8121002a134456085ef157d005600986110c72412449e893f15822b4c570891511563d142338015037606e440d8651098a0224012814b0dce1bac3a083f28243007451681212091014e5348adb003a184406d8abb00a6289a091c58d1451041e1238183020d04862688a2080a71c540d28b6f132e266c43c8052822b0dec49f8823129104461cd8090821f0dec2f6809081ff12f407580e911ce21c42a9872d09f103f619182f281ef037c1928f1681e722cc2cb40ed8bd620141ce861503560dc47a18639050224fc4a488691e8a21f460882c3234d01c62c5807081cf0b8404d40e580262ae206dc0db0135038655b809a81b306d404d407b857e01ea06bc7cb02dd032e2668639127e02e64558f45017103166ad8188817f458c50940bb864e0aac50688908173177c05740b786f6179c0a98032815b02b41319100815b1d3476840338c2a00cc31b40a78c2a17a40e140978c2a2dc2040c61301010246307858d0b45023e03a88ec810f1f3c1324081873e12ca02cc4db00b101fe45488ab00ea41c202bc5ed035218e449f8949115621f479a8057203d01f61d3819c80eb3d0479e888a80e313541f8406f874a03b426a814e80db22a4035cf411e7a1544697405186ea0aac0284005864a0012034c099173d017e3ee8763111d01663ba863880af0de4403839f13121602029c60f0a950146192823a809f45e4481404d89ae16ea025cd6b115624fc2c885c1015900fe23e88af0595002e7a0800b03a1006e2c6801a807b0e741b986150c6e12cc01e8d7d127900f61b9861502f218da017c3a906d90086175863680370e840bf882b0b7a3ee2002c17f0521000e2f585ed1639000600182bf00f60084000862f000a277c0fb83b3048e06b410a4005805e000c15f807b00420e2c1238001003600140da80db0c2218e449e893f1e8200f40628f5c807b004c01f83331479006e317802f00362162017c003057e01ec01082470962000401e883f005e104201ec003057e01ec01082470962006c5f980db0c2200f4062827b13520cf201ec4110036000400e8639127a25247a0887d086e0ccc01e403f95a2357c512403d947e09ac5194021800218bc0fc801b80060afc34c807a800b203c1dd8a05071603240028357061500161c582470192009c1da82790196001400c400380020afc00187c10036008401e841115b22aec51e8aa114aa092c2cd804f130e289c5628f41097e0cca01ec01b0042000401e8abb147a295456c861503d60b844b1403d8036008455d803b944e29542cd8ad8804300ec3178001007a142c0ae803f13de006c15f807b15b217ac55090f11372009c01040498452006201ec03b03d600fc30a801b0006211c4dc8ad915b605545b84035875200d201dc0010c5e07dc00d800300020afc03d884702e628f452a8a2715b22b6c30a838100762a445b28acd007a1d9c2ff8cdd02ae0aa4557404589aa18e201ecadb147a185451383ad158a05d44e186df222612dc1e2863880770e140bd401b857e01ec00080030036004c41f821d08a100be54880391479007e00984ad1571006e0018761071e000415f807b0c5e20fc426801f0cae1bcc10e801b0c1200fc01d842f005e0e74569841b159500ee30a862f0002142c0ae860900060afc03d8c670cca2a845488a5515b62b141b985e704d21c8c09b86391372161486984cd004e01e41fc82d880732d9456d402f8a9a2a7a00dc003109a000476440038006006c0da8411005a24fc7a283f4805b183c009846c803700bc00080030026067c00d82bf00f618bc0fc81f70072004c16f802c807321cc4a9821f017d00b62088a3d01ca095c1ce83a1150d006e0178003002600044218b49003607ac00e846d127a24fc7a08f3d115600b401b80c1095a1f7c25c831c806f004c55c855f144900b651c8a1509ee28ba00dc00300263b3400180010822030417080131692006c2dd4003857e01ec10e8002804f0934079846b016e025a011c4e32061001607b84748007000c01188e100020afc03d862f03ee0e141d683cb005a067c4a98005004e048410c821f052600da013c4e1043e25f400c83e302d201f4022400592a6318c4298d2b0eda009c3728d3705e60bc40028058805b18bc0008003004623840fb83cb057e01ec1d683850bfe318c27d802d00a600ec01c865d043217d403f8365043e3e0423580fe8073014c01c86d08077014c1d68385014e015c0938077025a467c1578f810032146c03f403980a6127c1d684e319ba167c683875b0a1e06cc0b0886f1eaa0c4a016cc6310a634ac3b686e5000a009c69b82f306de058402540279a561b94002848f06c611d407980f70256048c2574023805e00040118f590c2a0d4c18b82df0c5e318c00182bf00f6020c013849f10ba0e140f583cb00a62c4c02b86cd15220e840168363056a21bc3328b831fba037c3728ad903a20e0451b402d85be189c15f807b077600047ac858500be00b43d385010a1900b630a83a1039e289c4ed8ad8804f0c5c04182bf00f6138c16f85850c5e))) (q (ReplayFast.packedGroup 6 0x21f4165829b06a229a2070c2b9010f035c0438ac481af000c41f8ad881871e7431381ad101e13ec66a85a10af211a4235875d0cd63ebc355883d110d02a627185148077091c0d880d6801f22ac0e6400395ae030c0078003015203e400e81df0076038447988eb022a1614566862b035e203c27d8cd5092e11a423581d701de223c8318ffd0d5640b208ac1df06c2289a070c1df00760cac1b88217024a2b32054c0bf018603e402782b90152055407040a98572039c755894910fa0b2c6d3839b06a202a2001c00f0006077c088ca2700962b12001c0bf02aa03e400180c301c2043e15c804e81c33aac4a4887d1b4e0e6c05480db858a013a001c2bf000618bc00980e101ce2b3416f85b301f20dc41958111015213b476d821d068d013e4dc801b853a2952007c0030c5e07dc00d80f901aa013c51e80c3072a00740d6832b06e2203c30a82d7052223b40bb8915021e123c5668a550c4e13ec14b8cd514d21194234851703ae1c34007812f07de2abc26a84c48047008c23580da821f185416b88f311d60ffc562404f947a030c06a801d03021cf437f8395018e221c0a480f906560dc416b88ef11aa0b4c0fe8276803728f407c801b0b1a183c195839d047a289a00dc0d501f2030c00e8395110e013c51e80c3072a007444382d7003623b47a0886b152229a40138344809f183c0a4804f158903e60018aa0809f179c02783fe81cb292c8b68a1c81b7341c2cf83d908ae01e45f48fae81b325c40af836681ab000c14240c38c5e000c42e40bf80063e32016cec90007210c4238091000600740f5802d159a2b645138ad71b8219e456286b9155d000e04888430005003605f8b848007211c06181e101aa0ae44dc860f001a0e1c06c800309ae18e449f8add1abe28a206cc41515b103564dc80c303c2022406680d522c6295a06ac74513c22952066d16314b1030e421884715b228f456b85eb0c2a44b44c788eb019900b60168ad880f7091c1c38f8906ae2cfa006c84300f60794061800d159a01ec0db8ad9082a035203dca6915b201ec53f8a3d01aa22cc89640c38186078406181b715b2295451380d903ca26e206cc9e10e8a03564238ad6818728f453483a515b217ac0618a2703d60554111814e818728f45348ad914aa2b0c43540b194562b740258ac8811305cc4d08a2b124a28a2039d13d1ad62df202fce37227216b47fe4051859a42d2017c09103be1004053802f003a01cc0438415144e2b1456b81a900be295410e8a9104de014202fc05f01f208dc0bb8027077a03247d6871b06122a443cf81931eca0f8c4378a0701aa1062039c02f0bd62054307801d144e29a46e0839b01122b1408a84d500e60f92053c1df080200bc51380870c1e007456d8ac5073e04541f2842900e71614036c0f5155d014e5138adb073e267c5b78a68805f077c0178ad9007720fc2a48ecd10862a8451385ed080624fc4a488ab11aa21f45cf90b51ad6052404c82cb0bda0dc400e8ad715222b14195810f02220d2c534802701f201cc23c823714aa064c12e83e30bae0b3a01cc0c90dfe0e4c7b4402f83be07945f98ad9057e00743028039154e28b401d85850b1616540178ab480770074201893f129222ac43e8d6b05962b2c54b8dc514b60a5c10e8a6e8073007430282bf0a9200e42c2858b0b0e00ec4fc8a99005f1d7c017403b807e0d4400e8ac514d23714105403995420e7c1b888070072289c0d485ed08063404712893f11d61c344558a09216a090c160834e8073289c201893d016229a2017c2e507b21e4c06190390a790076208800114fe00540368847005a007456c402d882a2b5a00ac41115b601b401681eb00da007400a8abb00762b646c18a26805b000453f8adb00da00740168a69005e07ac513402f802a2d9400e806d06f62aec40383a50c2a06ac56c8a9102e20eac19d8f411e7a096c0e88287222500b600080d9005a29a449e8f3d014e2a1400fcae1082a2b7a00ec06d108601b44268013159a005400e8035003e17a401c80da803b2b6c036801d005e0054036802d127a2d6c029402f80da104442680e500da0054017801d83d60072072c015031629a2029c1eb00a5029e6238ad680a7007401780a715be28a452b805306b500be560802f1579029e2c690bb127a3cf47a48a2d014e296a06dca9706da2a4a036caa1000229fc00a861506e210440028a91043a01b4048c00114fd01b6036801514d2062c55f80db01d901b600a801300da299c0c580e480db0054000806d14d2062c53b406d95760dc400a839d00da17a4048853680db2b6c0368aa0820f2d94548406d9576004c0368acc813b2d940358081007a0ff2036c01501b617a41d488070c2a06ac31c835f127a3d04035863d0aa6119c7d0405380da029a00aca3d03ca28f40ef8014804b2a740438aa4802b18bc0fb8001004a29fc5508013159a00540298abb144e007452a83e70b3622ac56c893f107e00b2029cadb007e0d4200ac37101f20ee40d7801d002633ec3868a27002a08dc30880db020e18e449e893f122a22ac7a281b902962aec5668ad908ce131432887410139005667d870d06e2005467d83b901f21ab438681af003a004c31783930306041c42d81dd01b63ef42e3904912521c9439e82ec804b14fc108802515420dc400e80130c22036c31c893f1156) (q (ReplayFast.packedGroup 6 0x17b41bd808100e2184c31b893f11563d145cf90b50132052403d80970012159432880a50dca1cf44dc916d149e34843c98513149a13746b9407b8bda184c31b893f11562e7c04c8015076626f43c0916d00f501c6007802100f201cc04085ed00fa025c01d8acd002613ec2d085ff11e202bc8278070812f005415c838716ee100a040c37b0bda0054040801f0c26002431b86e5127e22ac7a28b9f123e02644dd8f89010f45b452b401f803e0ae400189bf15be358c52d40818bda00541d9807d0c2618dc49f88ab173e26f404c80a1014601ee52c8abf045601ea03ec00315c1016631b893f1e8a247c0118a28809b008c515402180b2184c0108079109a01342f68637127a24fc79e88ab173e0264059916d0f02066c00a82b91f1211f437f8a8a809b213403e8097109a01f415c804d127a3cf423e8a9080fb008c860896e80ef26b416589aa8043016403c807313721e0430980230bca0054011862f00422aea039c023144d0166048807700f22134039802300060ae420180c100b22a5c56f894103020c9c1ef4077812201e402480738bda000c4df8a5b09ae02d2024c023002a18bc01080588077000c30789bf22da296a010c80d0dfe01240fa400f8046003c58980150042184c31b893f129222ac43e803b06f62e7c85a8d6b013201f41cb80091aae1e543728ce514a23e2409c403b8046003c010803b144501260d783b3048e0e1c7c4836f019e02f415b80488077008c58986130c6e24fc455818500f90086007809100ee01cc4588991000624d4570400f8046021c309803b001e02a4010837104ea160404088f3218223ac026402180460bac043803b001e184c0548023143628748bf809c801f00840078403030e24f2010c6130046008449e8f3d017311f450d402180460082054c2b9004617b431b893f115642d46b5839722da294204ec84d1451025e30980230bc901de0018076810f008c00180870572043203cc0231f1901ce15c802300f2000c03989be8123008c04f40878046000c5168077801e2b2a01bc023057200da029c02300a501d60118eb6807b008c02c402b91aa341c1688cdc804700b4011810b007600ac0488a91007e043a015c02302160554011802d007a2a8456c8097005500f601e80150046042c06d80230216004c566803d005a0004073803b00ea17a453b803f151501d61cf835f0f1a2a4201ecaa100762134548802d00462b5c53c899d11762244015403b843a0052015c1e11479009e0018bf2804b1b5c31d40239372008c0ef8a3c8047009c05f802b0076009401686131372000400e801514fe2b341b8803d00462a4455781a7017100ae0168027005500f61cf8613064a1c8c5b38b991e2d00ae2968613000229fc56c8ac50b2e261c03a898e804f26e40ef8a3d1372005400e80c7067a0e540438025004e00ac3af89291f5e057c56684fb0b4243442498077026900ae015802d00760e7c00a89b9003a00e43098001018e29fc52a8371007a2d3c10e84cf01ee2a42012c9b9005e28f406189b9005a00743038001018e021c00a80250076041c06c81a301522abc2c5809d017f17ac56c403b937207ac5504025818626e4016801d0c0e00040f580150a5a009408383b30076068c05f8ac480770594003803a804b00040128a72818726e40178a3d13720074063802d002a030c5b28027067a3ebc1148a9081ab00742c2858b05ca2aba04ec015013a10ea061c02d1372007400a803903d600ac000801515422b142c380bf007a0dc452340bf802a099404ec09d127902e626a8f94810f26e400181eb17e50056534802d0b7e005405f802d010e07941d390c10b8901f65158d6b1591014e0888ad6802b00b42df8015005a000c05f8087036e014c03e4015810e06dc01680bf00fa0054061820b01722b62061c0c3005a021c0db8b6f132e22ac6b58ac4818702fc513407d874e0afc4d68a1d0e2a2dbc00e85ed0da638944cb807d099a16144558a99216a2e7c0a48863027100560018015137102fe01685bf010e078404380bf03be0ae44fb40bf810e00bc4dc40b9800618bc5ac400f801e35aa02cc0b9000600545168ac1137e184402c40b9800617b42f48b0c810f021c51e407580ea3dfa043c08714d1027e0018a2c810f371c0164023818e138c011401f8006007a03cc0030bda179c58a40718006290a037c8ab1b1e42d2016cadb0007000400140058716081c1108a070ddd000e53f802d0c5606bc001880f00de007401780d7000a37045628acd0f3a19dc17f8cd50b421ae40ca8248800b0014513406f800a02fa036c01d00da2b12016c0050059017e49f83d90171001602f81df00be0074001800500de030c566406f800a035c2f5805f003a181c06380f90006203c0378027147a2b3430a839d0c4e1e741418ac50e36165c4c3898f1e8223ac0e7880907ca18e40bb80df0b0a13348a3857f026a121c03c915480df28f456280f314d1001607c83710c1e01bc51e800506a101be001805f01ae021c07c85eb003a28f453480ed00de133404f8aae80770e4401d897080bf017c02780f880bf038415c860f01aa000c07c83710c5e035c2f589b901de1ebc06881550c7224fc7a2881910360a6c39e86e51c6e017c23483e107b214c42428255111e1fac3908a610d5601c2077c2b90bd6183c07386391292) (ReplayFast.packedGroup 6 0x19c00c803d00ba408c0808103038e0984149821d1f1217344fa86e880bb10c48ae80468013042c02188a10d66019c34780070012023400c801300ba242c01e91252046101201ec5030a0a00f45e5405d80860024009848d0942019c046801902161acc34780d10c86144c4a2805d000644ac0a381e3007a14143f18b5680b71acc033867a80b3000c2028623090d013e0278aa080ab433c1ec8012801308bc3598029219e10c400484331ee2101c033823300aa044c08e805b1cf9015611786b30052433c218800908663dc4033823300be01543ea840700b1017e11786b30052433c218800908663dc420380670466045c700805b8faa0166360895b1f92436c00040398006079c4208013007200da02bc84b0005014e0298e0b023637d2029c11d023238fa028c38d087101362ff85f9070622ac7a280af0376148c2ec84f0809704a47ae4049866a109a005c377073e0f0c4768621052223bc4558f510bf205f4005404580de10b2020c845000500fe0f38002804f009c062403d80c23f9a01dc32905ce00c201bcadb006729a46e38a3c8063289c0f68002805f354c4bf402d9542214456b402b92fa004a013c5f908dd00060008598804b000426f402380022f5a010c00116fd007e00089b6803b00045d44015875218841ea8997116a12e40e7877d08a5004e000809a801b003408f85271dd21f34796400d8e7a1f142938f250fa63baa004c05b022e04746fd400395aa00060008a7f00e600346e085ed000600740048585002617fc07a801509f602bc49f806d005a184c0224015955e162c566401380e60034007cdc1158900360078ad88007003c0048003005a00340398ad900260054566801f0bfe055c33a401f802a0ae46e0916314a100562c586130b0a021455785ff0bda0f6406583d2802701cc004800f000600b40068ad91b82184c0098acd0bda26cc2ff86b902ae0aa44d740138bda16142a4900f13660f4c2ff83d901950036016807313721e0455d4003801e00242c280210bda000c0098015003e0ae456680490bfe13ec00686b9015e19d47f0401f8bda1614011854905be178456e85ff00be089200ac0210006004c025858d0b260ae45668015003e1ae43a28fe113c2293200fc0cd1379005601180b11366294456389e08027004c00a8acc800700840018b971c62007c01e8445159900860118088802b14ac2c687811579003e007884d0012008400e8053002a009c015860509c60f6466e808300620094156402b955e164c56b40279d9a0022010c00f109a003c00a83ad001200bc015802700420ae4024861305722b3427d80410c0a17b44068585002a01d40d786290bc60554234846b0c7224fc45590b5029203742a083e3205a257c4b5918904c21abc78f4027803e0ae4013402b8046048c15c8037142e0de4091832f013e089c50d8a29055629e41938593132e00ac50f402f801e0e2440680090b0a00bc3098033057200fc0208605159a0124247803a8093008c30140418026039c4da915914a500fe019800f0712203400485850046089c3008037091e0cbc01dc4fb00ea06bc0cb86290bc64334234881c806f004c512403380420022017c00f0092009e01180030219007e001858d15bd003e0048015005a003c03c801d00722a84013801f00e617b4566802f062205240ac8325152100be2f6839f06e2201c52a8a91158a0aac165832502a60964028401f8046161c01f8a1b151a1d7c00f400f805a184c004801500e617b41bd8079001e00cc3af801f159a31f41888149147a01fc0dc401f805e28f42f6806b003e0352019caa100e600b403c801d002a00e40048613002a00845668c7d15ae295451e8271011e015a010c5491d99003e00a80790012008c3178085001e2b3200fc8a900d1002600a80090042007c01988070c2601cc0d485ed06f618dc49e8041009a184c2f68637127e22ac6b58f45003a000c01d8037123e355c0538d01153a2a7c1e78aa2808301cc2f680330c2618dc49e837b0352201c00f802100120054020804d809a0e8c1558e2522321c341218a09147901360f28a32808301cc2f680330c2618dc49f88ab216a05246b5894910fa24f479e8021152245fc23e82cb15462a741888a9e80670024010801f01220dec2f68003152e290c0f28611154e2544462401f805a01cc30a81ab0bda0dec05b80330c6e05440a5801f127900de51a842114810086004802d0c2601cc0d485ed0c6e24f449f88ab1ad642d40a8814b003e00540018a3d014e31f4566401f9e7a3d0440386df1a5e444c07f84b8801f31f40fb4009801e0084038801f0c2600242f68637127a24fc79e88ab1e8a01040268097123e016456680370bfe055c04389ba80b3000c23e806522e226aa026c6130bda18dc49e8f3d137a2a548b6847d05722962020c6130bda18dc49f894910fa24f479e8023000601dc01d8d571a02039403182b880772a9454a83251a01002600f8613001e0084011804d0bd60df400486370dca24fc4558f4510321cf401d82b9159a00dc27d85ff00b2168465390d10a2601040b5801701a6008c0568a1680b3184c02685eb00b100ee0108071003e01342f586130c6e24f479e80230171007e007802100f202442f6807d003e025c01d8acd002613ec2d085ff015e14ba038c021001e008c317807900e6)))) (q (q (ReplayFast.packedGroup 5 0x3c513400d8b562b5a004c3291a1d001e01680028003001c3478043219e002400084310d6600a40338003137241fc09a802b0026123402c40018012010c006800313720f04006868f008608cc03380071142433c219843100120a4c008828900aa43ac7ee86b30cca10144dc828f1b9a400415d85010a9209fc238840700b607b40f89125002e406c34a885505d21f0410d825305463db446788d11f92246c01280011e21005e2bb85a9002e05ba008c6b322ba0154875849d001a0a241478009000e010c450868f0d66008400885d1007a005c10d826d13c9005e15982c92255004624e848b0086001c24383c11371003602a90eb045e001c02188a10d661a3c1e3800d002e006424590a9221e004431485af0bc6120410d4011800e010c45090a900aa43ac00c848b001a005c1e386b3020a0424049801d096209b45038811002214041db85e300b6216200ec00700862284875848b221e0f1c11785131fb20edc01b40198d1e433c02a90eb001a005c21884330d6645741e386b300ce40a40e08b29095215f423487e8802f17f4001400d878e1acc006819122b9003602188a100aa0f1c00b8047062a1e448758009000e433c2188433045e1acc0338233003202340498655003e144c15e82e91006003400e88df22ba00862b68573038d00762fe8021003a0a5c011401f811a1ebc055838711be17f400f80f103ed011e021868f000e04f429280930caa0b2487f821a807b228403380190782025400f805b0bc500260048012802f0a3c18d83c68013001c02188a10d6600a486784310012011c0858433045e019c119805d0c0e00f43898051071a000c00b80930392078c0f7805f0a760a3c1e38ed3065a00345c0403d80ba001c02190cf07b21a3c3598029086208bc0048053043600f446c87ae80bf0e3416481c880bb001c347804311421acc01490cf08620024023810b00ce0174289800320fe016c02f85e3080a11a42358fc70cca006408181d903a60d7414482c880bf001c02190cf08621a3c35980290012000c83f805b008e176402f848722b9017e02e851300861acc01490cf08620024023822f00ce006402f81d903a603ec20283c70ad63f6202fc007008622843598029219e10c4004804700ce006404981c100ba144c001843307b2042c117823303e60efc1c28ff7057a2144424890711f61edc006802c80bb001c02188a1219e1a3c3598029086208bc0048053008e042c0338207007a005c049809500ba0704503826d0e720dbc7fb8f1b03e5017621880470216019c02e81db00b607d202ec1c70bc637c42fe838703f500f645086b3005210c4023810b0866) (q (ReplayFast.packedGroup 4 0x73c1db8c92803b2a84416800d15ae05f453f8ac51ea20ca400cca91009208741084017802e289c0d689b9105a003456b8aa106ee004c027800b01a21ebc1c8827b0776091c1108f69029226a45038a7f10221d1405d8a90802f26e4550839d105a003456b817d053a29fc52a838b00160fec0248538801f28f407189b8801b010456d400b97b226e2000c1cb000200341cc81f1154200cc5ad88a911da261c0178c6a800307b4007800b03da003c000821d058d003e0078001009229fa008c8b51e8208fc476813a801f07c4550400d8c4220b401a81cb002613940f6800f1436009c6e08a93151a07c42d5804d002a2a844cb88b5033e0744075800c801f0df43108253073217e40f88aa105962bc4192841d11da148c5b383310e821d247a083070daa1a6c04581d0801707c450e40018026032427281ed00162a44513837715e22d941ab80130bfa148c37281c1165209dc253892d0d1e003c5408a7b0b4a27d40008578801f0ddc57885230dca194439e838b04f2090c1b18307115223b46358839029203f2005c62110f6286c538800b06460a82006c1ed001a009c0ff8a1a801b444c25c801309ca07b4006800f11de0b2c548400f8d363d142cb800f144603a438785f9008a1942007c77d002601342ce8416801b00e456c81ed001a) (ReplayFast.packedGroup 3 0xa747a08a5511da091c1658a7f00223d740688a26801f28f400680071542000c10187850c7e289c0f6800e801b001c001800595b621040024007800607a400183bf000e003400a8acd039631bc0f8800e802b003400181e9000607bc513884f15b20e0c1df8007002a009c5628a7f1c0e228c4c38d1b1521003656d88490005001656c8aa10006004c416800d15ae005c51e81af077a00fc027800b03c6289c2fc800514fe1d1420e8350800b091c1c589070009005e56c8aa1105a003456b839d002e00c40be8a7f003a007c566803b0031007e1ce882d001a2b5c0be8a7f00060f5445a88ef1072351430f83231522))) (q (ReplayFast.packedGroup 2 0x12c53f400f8c3a0e7c47688ef1e7a22ac7a290f310661e2434d870f001d002e003800d0015003e32885230f2a158a006c03f0001002e10e800a80030004006882d043a00da000ca3d001a20b4001800715422a440078ad700ae2b6401b8011137207b40008a2705c62952008c00715422a4451e80130b12) (q (ReplayFast.packedGroup 1 0xc0068ad903c6212c5138ad706ea0022006c00d1372001c550801b001a26e40038aa1053629a40058a910002000c009847103c6091c513800f0596) (ReplayFast.packedGroup 0 0x1c001800500162a4400080071542)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40957 : (runProg 6 (evenMask 217) (s40957,get4 s40957 0) p40957).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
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
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5931 := (m.poolC false [51] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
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
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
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
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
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
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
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
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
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
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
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
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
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
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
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
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h24 h56 h64 h76 h80 h83 h88 h103 h120 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u19 := (R u83 Z936 83)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4105 u12 12) u56 56) u76 76) u120 120)
  have u81 := (R (R (R (R Z4106 u12 12) u56 56) u76 76) u120 120)
  have u33 := (R (R (R (R Z4107 u12 12) u56 56) u76 76) u120 120)
  have u97 := (R (R (R (R Z4108 u12 12) u56 56) u76 76) u120 120)
  have u84 := (R (R (R (R (R Z4948 u12 12) u20 20) u56 56) u76 76) u120 120)
  have u39 := (R (R (R (R (R Z5032 u12 12) u56 56) u76 76) u103 103) u120 120)
  have good : Claims4 f s40957 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3098,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z905 u17 17) u20 20),Z4865,(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z5813 u56 56) u120 120),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u109 Z2361 109),Z6742,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u84 Z183 84),Z3351,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u24 Z1151 24),(R (R Z4988 u12 12) u76 76),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1946,Z6080,Z1946,Z1946⟩,⟨(R u113 Z2551 113),Z7150,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z348 u103 103),Z3639,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1366,Z5150,Z1366,Z1366⟩,⟨(R u109 Z2121 109),Z6268,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2781 u120 120),Z7752,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z532,Z3861,Z532,Z532⟩,⟨(R u29 Z1509 29),(R (R Z5503 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2240,Z6572,Z2240,Z2240⟩,Z3004⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u128 Z3196 128),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 (R u83 Z969 83) 84),(R (R Z4912 u12 12) u76 76),(R u84 (R u83 Z969 83) 84),(R u84 (R u83 Z969 83) 84)⟩,⟨Z1831,Z5960,Z1831,Z1831⟩,⟨(R u45 Z2398 45),Z6860,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z261,Z3422,Z261,Z261⟩,⟨(R (R u24 (R Z1223 u20 20) 24) u56 56),(R (R (R (R Z5008 u12 12) u56 56) u76 76) u120 120),(R (R u24 (R Z1223 u20 20) 24) u56 56),(R (R u24 (R Z1223 u20 20) 24) u56 56)⟩,⟨Z1969,Z6128,Z1969,Z1969⟩,⟨(R u113 Z2602 113),Z7345,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z380,Z3707,Z380,Z380⟩,⟨Z1409,Z5192,Z1409,Z1409⟩,⟨Z2165,Z6372,Z2165,Z2165⟩,⟨(R (R Z2836 u103 103) u120 120),Z7812,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4733 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1565 29),(R (R Z5547 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2271,Z6604,Z2271,Z2271⟩,Z3033⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u128 Z3293 128),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u84 Z1041 84) u88 88),(R (R Z4935 u12 12) u76 76),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1853,Z6002,Z1853,Z1853⟩,⟨(R u80 Z2474 80),Z6985,(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨Z285,Z3491,Z285,Z285⟩,⟨Z1310,(R (R Z5028 u12 12) u76 76),Z1310,Z1310⟩,⟨(R u39 Z1995 39),Z6162,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R (R Z2654 u20 20) u56 56),Z7537,(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩⟩,⟨⟨(R u65 Z441 65),Z3760,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1452,(R (R Z5294 u56 56) u120 120),Z1452,Z1452⟩,⟨Z2185,Z6500,Z2185,Z2185⟩,Z2953⟩,⟨⟨(R u80 Z711 80),Z4753,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u24 Z1611 24),(R (R Z5621 u56 56) u120 120),(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u45 Z2302 45),Z6642,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3052⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3318,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1109 24),(R (R Z4969 u12 12) u76 76),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z1869,Z6036,Z1869,Z1869⟩,⟨(R u113 Z2512 113),Z7088,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z308,Z3586,Z308,Z308⟩,⟨Z1345,(R (R Z5056 u12 12) u76 76),Z1345,Z1345⟩,⟨Z2067,Z6214,Z2067,Z2067⟩,⟨(R u113 Z2726 113),Z7710,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z495,Z3811,Z495,Z495⟩,⟨(R u93 Z1492 93),(R (R Z5439 u56 56) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2221,Z6536,Z2221,Z2221⟩,Z2985⟩,⟨⟨(R u80 Z806 80),(R (R Z4809 u56 56) u120 120),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1755,Z5759,Z1755,Z1755⟩,⟨(R u109 Z2326 109),Z6682,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3081⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u45 (R u29 Z3124 29) 45),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z921 84),Z4891,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1819,Z5851,Z1819,Z1819⟩,⟨(R u109 Z2365 109),Z6799,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3357,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u83 Z1186 83),(R (R Z4992 u12 12) u76 76),(R u83 Z1186 83),(R u83 Z1186 83)⟩,⟨Z1954,Z6088,Z1954,Z1954⟩,⟨(R u113 Z2555 113),Z7205,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3645,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1381 u19 19),Z5158,(R Z1381 u19 19),(R Z1381 u19 19)⟩,⟨Z2136,Z6276,Z2136,Z2136⟩,⟨Z2785,Z7773,Z2785,Z2785⟩⟩,⟨⟨(R Z536 u12 12),Z3874,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1530 93),Z5509,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2245,Z6580,Z2245,Z2245⟩,Z3012⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3202,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u83 Z979 83),(R (R Z4918 u12 12) u76 76),(R u83 Z979 83),(R u83 Z979 83)⟩,⟨Z1835,Z5968,Z1835,Z1835⟩,⟨(R u109 Z2421 109),Z6866,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z267,Z3451,Z267,Z267⟩,⟨Z1254,(R (R Z5012 u12 12) u76 76),Z1254,Z1254⟩,⟨Z1974,Z6136,Z1974,Z1974⟩,⟨(R u113 Z2612 113),Z7370,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z386,Z3719,Z386,Z386⟩,⟨Z1420,Z5216,Z1420,Z1420⟩,⟨Z2173,Z6380,Z2173,Z2173⟩,⟨Z2893,Z7830,Z2893,Z2893⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4738 u12 12) u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1569 29),Z5578,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2279,Z6612,Z2279,Z2279⟩,Z3038⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u128 Z3300 128),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1076 93),(R (R Z4954 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1857,Z6008,Z1857,Z1857⟩,⟨(R u80 Z2479 80),Z7013,(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨Z289,Z3521,Z289,Z289⟩,⟨Z1323,(R (R Z5040 u12 12) u76 76),Z1323,Z1323⟩,⟨(R u39 Z2001 39),Z6180,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2668,Z7542,Z2668,Z2668⟩⟩,⟨⟨Z459,Z3764,Z459,Z459⟩,⟨(R u29 Z1468 29),Z5302,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2189,Z6508,Z2189,Z2189⟩,Z2964⟩,⟨⟨Z722,Z4765,Z722,Z722⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5652,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u109 Z2314 109),Z6654,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3060⟩⟩,⟨⟨⟨Z141,Z3323,Z141,Z141⟩,⟨Z1128,(R (R (R (R Z4975 u12 12) u56 56) u76 76) u120 120),Z1128,Z1128⟩,⟨(R u109 Z1905 109),Z6048,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2523 49),Z7092,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u39 Z315 39),Z3595,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1351,Z5092,Z1351,Z1351⟩,⟨(R Z2078 u103 103),Z6224,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2743,Z7720,Z2743,Z2743⟩⟩,⟨⟨Z505,Z3824,Z505,Z505⟩,⟨(R u93 Z1496 93),Z5452,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2225,Z6544,Z2225,Z2225⟩,Z2989⟩,⟨⟨(R u80 Z813 80),(R (R Z4822 u56 56) u120 120),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R Z1761 u97 97),Z5777,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u45 Z2331 45),Z6692,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u128 Z3085 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u109 (R u93 Z3150 93) 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z925 84),(R (R Z4900 u56 56) u120 120),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1823,Z5879,Z1823,Z1823⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6840,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3375,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u83 Z1192 83),(R (R (R (R Z4998 u12 12) u56 56) u76 76) u120 120),(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨Z1961,Z6096,Z1961,Z1961⟩,⟨Z2574,Z7249,Z2574,Z2574⟩⟩,⟨⟨Z357,Z3672,Z357,Z357⟩,⟨(R u83 Z1395 83),Z5175,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2150,Z6360,Z2150,Z2150⟩,⟨(R u39 Z2804 39),Z7797,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z554,Z3879,Z554,Z554⟩,⟨(R u93 Z1534 93),Z5519,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2254,Z6588,Z2254,Z2254⟩,Z3022⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3234 u64 64),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 (R u83 Z1018 83) 84),(R (R Z4923 u12 12) u76 76),(R u84 (R u83 Z1018 83) 84),(R u84 (R u83 Z1018 83) 84)⟩,⟨Z1845,Z5988,Z1845,Z1845⟩,⟨Z2446,Z6894,Z2446,Z2446⟩⟩,⟨⟨Z273,Z3458,Z273,Z273⟩,⟨(R u93 Z1281 93),(R (R Z5018 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z1983 39),Z6144,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u113 (R u83 Z2616 83) 113),Z7516,(R u113 (R u83 Z2616 83) 113),(R u113 (R u83 Z2616 83) 113)⟩⟩,⟨⟨(R u80 Z394 80),Z3732,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R (R Z1438 u12 12) u20 20),Z5228,(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨Z2177,Z6388,Z2177,Z2177⟩,⟨(R u113 Z2927 113),Z7846,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4742 u12 12) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1583 93),Z5589,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2290 u76 76),Z6620,(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3044⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u128 Z3309 128),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1091 u81 81),(R (R Z4959 u12 12) u76 76),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1861,Z6016,Z1861,Z1861⟩,⟨(R u49 Z2491 49),Z7029,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z293,Z3550,Z293,Z293⟩,⟨Z1330,(R (R Z5045 u12 12) u76 76),Z1330,Z1330⟩,⟨(R u39 Z2032 39),Z6198,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R Z2675 u120 120),Z7547,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z476,Z3773,Z476,Z476⟩,⟨(R u93 Z1484 93),Z5418,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2199,Z6516,Z2199,Z2199⟩,Z2973⟩,⟨⟨(R Z748 u16 16),Z4777,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1734 u33 33),(R (R Z5713 u56 56) u120 120),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u109 Z2318 109),Z6662,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3067⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3327,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1141,(R (R Z4979 u12 12) u76 76),Z1141,Z1141⟩,⟨Z1924,Z6064,Z1924,Z1924⟩,⟨(R u49 Z2527 49),Z7121,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z328,Z3616,Z328,Z328⟩,⟨Z1355,(R (R Z5111 u56 56) u120 120),Z1355,Z1355⟩,⟨(R Z2082 u120 120),Z6240,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R Z2757 u56 56),Z7733,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z509 u76 76),Z3847,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1501 29),(R (R Z5469 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2232,Z6552,Z2232,Z2232⟩,Z2993⟩,⟨⟨(R u80 Z823 80),(R (R Z4845 u56 56) u120 120),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u39 Z1770 39),Z5786,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u45 Z2335 45),Z6704,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u128 Z3090 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R Z3181 u64 64),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z929,(R (R Z4907 u12 12) u76 76),Z929,Z929⟩,⟨Z1827,Z5939,Z1827,Z1827⟩,⟨(R u45 Z2394 45),Z6849,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z247,Z3395,Z247,Z247⟩,⟨(R u24 Z1204 24),(R (R Z5002 u12 12) u76 76),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1965,Z6108,Z1965,Z1965⟩,⟨(R u49 Z2578 49),Z7312,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u24 Z365 24),Z3691,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1402,(R (R Z5188 u56 56) u120 120),Z1402,Z1402⟩,⟨Z2156,Z6368,Z2156,Z2156⟩,⟨Z2828,Z7801,Z2828,Z2828⟩⟩,⟨⟨Z558,Z3883,Z558,Z558⟩,⟨(R u29 Z1554 29),Z5535,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2267 u12 12),Z6596,(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3029⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u128 Z3244 128),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 (R u83 Z1025 83) 84),(R (R Z4928 u12 12) u76 76),(R u84 (R u83 Z1025 83) 84),(R u84 (R u83 Z1025 83) 84)⟩,⟨Z1849,Z5996,Z1849,Z1849⟩,⟨(R (R Z2459 u16 16) u64 64),Z6951,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z281,Z3464,Z281,Z281⟩,⟨(R u93 Z1293 93),(R (R Z5023 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1989 39),Z6154,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R (R Z2650 u20 20) u56 56),Z7531,(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩⟩,⟨⟨(R u1 Z408 1),Z3739,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u84 Z1444 84),Z5251,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2181,Z6396,Z2181,Z2181⟩,(R u113 Z2939 113)⟩,⟨⟨(R Z694 u16 16),(R (R (R (R Z4747 u12 12) u56 56) u76 76) u120 120),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1593 93),(R (R Z5613 u56 56) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2294 u76 76),Z6632,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3048⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),(R u128 (R Z3314 u120 120) 128),(R u83 (R u65 Z117 65) 83),(R u83 (R u65 Z117 65) 83)⟩,⟨Z1101,(R (R Z4964 u12 12) u76 76),Z1101,Z1101⟩,⟨Z1865,Z6024,Z1865,Z1865⟩,⟨(R u113 Z2506 113),Z7084,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z297,Z3575,Z297,Z297⟩,⟨Z1341,(R (R (R (R Z5052 u12 12) u56 56) u76 76) u120 120),Z1341,Z1341⟩,⟨Z2041,Z6206,Z2041,Z2041⟩,⟨(R u113 Z2713 113),Z7689,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z483 u12 12),Z3795,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1488 93),Z5433,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2217,Z6524,Z2217,Z2217⟩,Z2979⟩,⟨⟨(R u80 Z758 80),Z4800,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1749,(R (R Z5747 u56 56) u120 120),Z1749,Z1749⟩,⟨(R u109 Z2322 109),Z6674,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3075 u64 64)⟩⟩,⟨⟨⟨Z174,Z3335,Z174,Z174⟩,⟨(R Z1145 u88 88),(R (R Z4984 u12 12) u76 76),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1940,Z6072,Z1940,Z1940⟩,⟨(R u49 Z2531 49),Z7137,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z334,Z3632,Z334,Z334⟩,⟨Z1359,Z5135,Z1359,Z1359⟩,⟨(R Z2107 u33 33),Z6258,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2777,Z7742,Z2777,Z2777⟩⟩,⟨⟨Z524,Z3854,Z524,Z524⟩,⟨(R u29 Z1505 29),Z5478,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2236,Z6560,Z2236,Z2236⟩,Z2997⟩,⟨⟨(R u80 (R Z828 u76 76) 80),Z4858,(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨Z1799,Z5800,Z1799,Z1799⟩,⟨(R u45 Z2339 45),Z6724,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3094⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3102,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z906 u17 17) u20 20),(R (R Z4872 u56 56) u120 120),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R Z1815 u97 97),(R (R Z5847 u56 56) u120 120),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u109 Z2362 109),Z6756,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u84 Z186 84),Z3352,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u24 Z1156 24),(R (R Z4989 u12 12) u76 76),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z1948,Z6082,Z1948,Z1948⟩,⟨(R u113 Z2552 113),Z7153,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3641,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1367,(R (R Z5153 u56 56) u120 120),Z1367,Z1367⟩,⟨(R u109 Z2122 109),Z6270,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2782 u120 120),Z7761,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z533 u12 12),Z3866,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1510 29),(R (R Z5505 u56 56) u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2241,Z6574,Z2241,Z2241⟩,Z3005⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u128 Z3197 128),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 (R u83 Z970 83) 84),(R (R Z4914 u12 12) u76 76),(R u84 (R u83 Z970 83) 84),(R u84 (R u83 Z970 83) 84)⟩,⟨Z1832,Z5962,Z1832,Z1832⟩,⟨(R u109 Z2409 109),Z6861,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z262,Z3424,Z262,Z262⟩,⟨(R (R u24 (R Z1224 u20 20) 24) u56 56),(R (R Z5009 u12 12) u76 76),(R (R u24 (R Z1224 u20 20) 24) u56 56),(R (R u24 (R Z1224 u20 20) 24) u56 56)⟩,⟨Z1971,Z6130,Z1971,Z1971⟩,⟨(R u113 Z2603 113),Z7354,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u80 Z381 80),Z3708,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1413,Z5209,Z1413,Z1413⟩,⟨Z2166,Z6374,Z2166,Z2166⟩,⟨(R (R Z2837 u103 103) u120 120),Z7820,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4734 u12 12) u76 76),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1566 29),Z5556,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2273,Z6606,Z2273,Z2273⟩,Z3034⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u128 Z3294 128),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1042,(R (R Z4936 u12 12) u76 76),Z1042,Z1042⟩,⟨Z1854,Z6003,Z1854,Z1854⟩,⟨(R u80 Z2476 80),Z6993,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨Z286,Z3493,Z286,Z286⟩,⟨Z1311,(R (R Z5036 u12 12) u76 76),Z1311,Z1311⟩,⟨(R u39 Z1996 39),Z6164,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2662,Z7539,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z446 65),Z3761,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u84 Z1454 84),Z5295,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨Z2186,Z6502,Z2186,Z2186⟩,Z2958⟩,⟨⟨(R u80 Z712 80),Z4756,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5623,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2303 45),Z6644,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3054⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),Z3319,(R u83 (R u65 Z128 65) 83),(R u83 (R u65 Z128 65) 83)⟩,⟨(R u24 Z1111 24),(R (R Z4970 u12 12) u76 76),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1870,Z6038,Z1870,Z1870⟩,⟨(R u113 Z2515 113),Z7089,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u39 Z309 39),Z3587,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1347,Z5066,Z1347,Z1347⟩,⟨Z2069,Z6216,Z2069,Z2069⟩,⟨Z2731,Z7712,Z2731,Z2731⟩⟩,⟨⟨Z502,Z3813,Z502,Z502⟩,⟨(R u93 Z1493 93),Z5441,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2222,Z6538,Z2222,Z2222⟩,Z2986⟩,⟨⟨(R u80 Z807 80),Z4811,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1756,(R (R Z5770 u56 56) u120 120),Z1756,Z1756⟩,⟨(R u109 Z2328 109),Z6683,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3082⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R u45 (R u29 Z3125 29) 45),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u84 Z922 84),(R (R Z4894 u56 56) u120 120),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1820,Z5852,Z1820,Z1820⟩,⟨Z2381,Z6831,Z2381,Z2381⟩⟩,⟨⟨(R u1 Z206 1),Z3359,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u83 Z1187 83),(R (R Z4993 u12 12) u76 76),(R u83 Z1187 83),(R u83 Z1187 83)⟩,⟨Z1956,Z6090,Z1956,Z1956⟩,⟨(R u113 Z2556 113),Z7206,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z353,Z3647,Z353,Z353⟩,⟨(R Z1382 u19 19),Z5163,(R Z1382 u19 19),(R Z1382 u19 19)⟩,⟨Z2138,Z6278,Z2138,Z2138⟩,⟨(R Z2786 u120 120),Z7776,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z537 u12 12),Z3875,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1531 93),Z5510,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2247,Z6582,Z2247,Z2247⟩,Z3017⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3209,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u83 Z980 83),(R (R Z4919 u12 12) u76 76),(R u83 Z980 83),(R u83 Z980 83)⟩,⟨Z1836,Z5974,Z1836,Z1836⟩,⟨(R u109 Z2424 109),Z6876,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z268,Z3452,Z268,Z268⟩,⟨(R u29 Z1255 29),(R (R Z5014 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1975,Z6138,Z1975,Z1975⟩,⟨(R u113 Z2613 113),Z7390,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u80 Z388 80),Z3726,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1426,(R (R Z5218 u56 56) u120 120),Z1426,Z1426⟩,⟨Z2174,Z6382,Z2174,Z2174⟩,⟨(R u49 Z2895 49),Z7835,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4739 u12 12) u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1580 93),(R (R Z5581 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2280,Z6614,Z2280,Z2280⟩,Z3041⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u128 Z3302 128),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1077 93),(R (R Z4955 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1858,Z6010,Z1858,Z1858⟩,⟨(R u128 (R u80 Z2480 80) 128),Z7014,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨Z290,Z3546,Z290,Z290⟩,⟨Z1327,(R (R Z5041 u12 12) u76 76),Z1327,Z1327⟩,⟨(R u39 Z2002 39),Z6192,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u84 Z2669 84),Z7543,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z465,Z3765,Z465,Z465⟩,⟨(R u29 Z1473 29),(R (R Z5307 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2191,Z6510,Z2191,Z2191⟩,Z2965⟩,⟨⟨Z724,Z4767,Z724,Z724⟩,⟨(R u128 (R u80 Z1651 80) 128),(R (R Z5668 u56 56) u120 120),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u109 Z2315 109),Z6656,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3061⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3324,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1131,(R (R Z4976 u12 12) u76 76),Z1131,Z1131⟩,⟨(R u109 Z1906 109),Z6058,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2524 49),Z7093,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u39 Z318 39),Z3613,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1352,Z5093,Z1352,Z1352⟩,⟨(R (R Z2079 u103 103) u120 120),Z6226,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z2751,Z7721,Z2751,Z2751⟩⟩,⟨⟨(R Z506 u76 76),Z3825,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1497 93),Z5453,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2229,Z6546,Z2229,Z2229⟩,Z2990⟩,⟨⟨(R u80 Z817 80),Z4824,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R Z1762 u97 97),Z5778,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u45 Z2332 45),Z6694,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u109 (R u93 Z3151 93) 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z926,Z4901,Z926,Z926⟩,⟨Z1824,Z5883,Z1824,Z1824⟩,⟨(R u45 Z2385 45),Z6841,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3382,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u83 Z1193 83),(R (R Z4999 u12 12) u76 76),(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨Z1962,Z6102,Z1962,Z1962⟩,⟨Z2575,Z7265,Z2575,Z2575⟩⟩,⟨⟨(R u24 Z359 24),Z3675,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1396,Z5176,Z1396,Z1396⟩,⟨Z2151,Z6362,Z2151,Z2151⟩,⟨Z2805,Z7798,Z2805,Z2805⟩⟩,⟨⟨Z555,Z3880,Z555,Z555⟩,⟨(R u93 Z1535 93),Z5522,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2259,Z6590,Z2259,Z2259⟩,Z3023⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3235 u64 64),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 (R u83 Z1019 83) 84),(R (R Z4925 u12 12) u76 76),(R u84 (R u83 Z1019 83) 84),(R u84 (R u83 Z1019 83) 84)⟩,⟨Z1846,Z5990,Z1846,Z1846⟩,⟨(R Z2456 u64 64),Z6909,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z275,Z3460,Z275,Z275⟩,⟨(R u93 Z1286 93),(R (R Z5019 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z1984 39),Z6146,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u113 (R u83 Z2617 83) 113),Z7522,(R u113 (R u83 Z2617 83) 113),(R u113 (R u83 Z2617 83) 113)⟩⟩,⟨⟨(R u80 Z397 80),Z3733,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1440,(R (R Z5231 u56 56) u120 120),Z1440,Z1440⟩,⟨Z2178,Z6390,Z2178,Z2178⟩,(R u113 Z2928 113)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4744 u12 12) u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1590 93),Z5599,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2291 u76 76),Z6622,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3045⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u128 (R Z3311 u120 120) 128),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1095,(R (R Z4960 u12 12) u76 76),Z1095,Z1095⟩,⟨Z1862,Z6018,Z1862,Z1862⟩,⟨(R u49 Z2492 49),Z7039,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z294,Z3555,Z294,Z294⟩,⟨Z1333,(R (R Z5046 u12 12) u76 76),Z1333,Z1333⟩,⟨(R u39 Z2034 39),Z6200,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2681,Z7550,Z2681,Z2681⟩⟩,⟨⟨Z478,Z3774,Z478,Z478⟩,⟨(R u93 Z1485 93),Z5422,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2205,Z6518,Z2205,Z2205⟩,Z2975⟩,⟨⟨(R u80 Z755 80),(R (R Z4780 u56 56) u120 120),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1735 u33 33),(R (R Z5721 u56 56) u120 120),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u109 Z2319 109),Z6664,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3068⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3328,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R Z1142 u88 88),(R (R Z4980 u12 12) u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1934,Z6066,Z1934,Z1934⟩,⟨(R u49 Z2528 49),Z7129,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z329,Z3618,Z329,Z329⟩,⟨Z1356,Z5117,Z1356,Z1356⟩,⟨Z2083,Z6252,Z2083,Z2083⟩,⟨Z2768,Z7734,Z2768,Z2768⟩⟩,⟨⟨Z510,Z3848,Z510,Z510⟩,⟨(R u29 Z1502 29),Z5472,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2233,Z6554,Z2233,Z2233⟩,Z2994⟩,⟨⟨(R u80 (R Z824 u76 76) 80),Z4847,(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,⟨(R u39 Z1782 39),Z5787,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u45 Z2336 45),Z6713,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u128 Z3091 128)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3182 u64 64),Z35,Z35⟩,⟨(R Z934 u81 81),(R (R Z4909 u12 12) u76 76),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1828,Z5954,Z1828,Z1828⟩,⟨(R u45 Z2395 45),Z6850,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z255,Z3399,Z255,Z255⟩,⟨(R u24 Z1209 24),(R (R Z5003 u12 12) u76 76),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z1966,Z6114,Z1966,Z1966⟩,⟨(R u49 Z2586 49),Z7313,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u24 Z369 24),Z3694,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u83 Z1403 83),(R (R Z5189 u56 56) u120 120),(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨Z2159,Z6369,Z2159,Z2159⟩,⟨Z2831,Z7805,Z2831,Z2831⟩⟩,⟨⟨(R Z559 u76 76),Z3884,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1555 29),Z5539,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2268 u12 12),Z6601,(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3030⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u128 Z3245 128),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1029 84),(R (R Z4930 u12 12) u76 76),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1850,Z5998,Z1850,Z1850⟩,⟨(R (R Z2460 u16 16) u64 64),Z6952,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z282,Z3465,Z282,Z282⟩,⟨(R u93 Z1299 93),(R (R (R (R Z5025 u12 12) u56 56) u76 76) u120 120),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u39 Z1990 39),Z6156,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R (R Z2651 u20 20) u56 56),Z7532,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u1 Z415 1),Z3756,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1446,(R (R Z5254 u56 56) u120 120),Z1446,Z1446⟩,⟨Z2182,Z6494,Z2182,Z2182⟩,Z2942⟩,⟨⟨(R Z695 u16 16),(R (R Z4748 u12 12) u76 76),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1594 93),Z5614,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2297 45),Z6634,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3049⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u128 (R Z3315 u120 120) 128),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1105,(R (R Z4965 u12 12) u76 76),Z1105,Z1105⟩,⟨Z1866,Z6030,Z1866,Z1866⟩,⟨(R u113 Z2507 113),Z7085,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z298,Z3581,Z298,Z298⟩,⟨Z1342,(R (R (R (R Z5053 u12 12) u56 56) u76 76) u120 120),Z1342,Z1342⟩,⟨Z2045,Z6208,Z2045,Z2045⟩,⟨(R u113 Z2714 113),Z7705,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z485 u12 12),Z3797,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u93 Z1489 93),Z5434,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2218,Z6526,Z2218,Z2218⟩,Z2982⟩,⟨⟨(R u80 Z759 80),Z4803,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1751,Z5751,Z1751,Z1751⟩,⟨(R u109 Z2323 109),Z6678,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3077 u64 64)⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3337,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1146,(R (R Z4985 u12 12) u76 76),Z1146,Z1146⟩,⟨Z1941,Z6074,Z1941,Z1941⟩,⟨(R u49 Z2532 49),Z7145,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z340,Z3633,Z340,Z340⟩,⟨Z1360,Z5136,Z1360,Z1360⟩,⟨(R u109 Z2110 109),Z6260,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2778,Z7745,Z2778,Z2778⟩⟩,⟨⟨Z525,Z3856,Z525,Z525⟩,⟨(R u29 Z1506 29),Z5479,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2237,Z6562,Z2237,Z2237⟩,Z2998⟩,⟨⟨(R u80 (R Z829 u76 76) 80),Z4859,(R u80 (R Z829 u76 76) 80),(R u80 (R Z829 u76 76) 80)⟩,⟨Z1800,(R (R Z5807 u56 56) u120 120),Z1800,Z1800⟩,⟨(R u109 Z2356 109),Z6737,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u128 Z3095 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u45 (R u29 Z3115 29) 45),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z907 u17 17) u20 20),Z4886,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z5848 u56 56) u120 120),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u109 Z2363 109),Z6772,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R Z189 u76 76),Z3353,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u24 Z1158 24),(R (R Z4990 u12 12) u76 76),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1951,Z6084,Z1951,Z1951⟩,⟨(R u113 Z2553 113),Z7165,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z350 u103 103),Z3642,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1370,Z5154,Z1370,Z1370⟩,⟨(R u109 Z2128 109),Z6272,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2783 u120 120),Z7769,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z534 u12 12),Z3868,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1527 93),Z5506,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2242,Z6576,Z2242,Z2242⟩,Z3006⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u128 Z3198 128),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 (R u83 Z971 83) 84),(R (R Z4915 u12 12) u76 76),(R u84 (R u83 Z971 83) 84),(R u84 (R u83 Z971 83) 84)⟩,⟨Z1833,Z5964,Z1833,Z1833⟩,⟨(R u109 Z2411 109),Z6863,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z263,Z3427,Z263,Z263⟩,⟨(R (R u24 (R Z1226 u20 20) 24) u56 56),(R (R Z5010 u12 12) u76 76),(R (R u24 (R Z1226 u20 20) 24) u56 56),(R (R u24 (R Z1226 u20 20) 24) u56 56)⟩,⟨Z1972,Z6132,Z1972,Z1972⟩,⟨(R u113 Z2604 113),Z7355,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z383,Z3715,Z383,Z383⟩,⟨Z1414,Z5213,Z1414,Z1414⟩,⟨Z2170,Z6376,Z2170,Z2170⟩,⟨(R (R Z2838 u103 103) u120 120),Z7821,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z564,(R (R Z4736 u12 12) u76 76),Z564,Z564⟩,⟨(R u29 Z1567 29),(R (R Z5568 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2274,Z6608,Z2274,Z2274⟩,Z3035⟩⟩,⟨⟨⟨Z87,(R u128 Z3296 128),Z87,Z87⟩,⟨(R Z1065 u17 17),(R (R Z4952 u12 12) u76 76),(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨Z1855,Z6004,Z1855,Z1855⟩,⟨(R u128 (R u80 Z2477 80) 128),Z7009,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩⟩,⟨⟨Z287,Z3495,Z287,Z287⟩,⟨Z1321,(R (R (R (R Z5038 u12 12) u56 56) u76 76) u120 120),Z1321,Z1321⟩,⟨(R u39 Z1998 39),Z6172,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u84 Z2663 84),Z7540,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R u65 Z447 65),Z3762,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u84 Z1457 84),Z5296,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨Z2187,Z6504,Z2187,Z2187⟩,Z2959⟩,⟨⟨Z714,Z4758,Z714,Z714⟩,⟨(R u128 (R u80 Z1642 80) 128),(R (R Z5648 u56 56) u120 120),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u45 Z2312 45),Z6646,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3055⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3320,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1114,(R (R Z4972 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1871,Z6040,Z1871,Z1871⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7090,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨(R u39 Z310 39),Z3589,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1349,(R (R Z5069 u56 56) u120 120),Z1349,Z1349⟩,⟨Z2071,Z6218,Z2071,Z2071⟩,⟨Z2734,Z7715,Z2734,Z2734⟩⟩,⟨⟨Z503,Z3816,Z503,Z503⟩,⟨(R u93 Z1494 93),Z5442,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2223,Z6540,Z2223,Z2223⟩,Z2987⟩,⟨⟨(R u80 Z811 80),Z4812,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R Z1759 u97 97),Z5772,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2329,Z6684,Z2329,Z2329⟩,(R u128 Z3083 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u109 (R u93 Z3141 93) 109),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z923 84),Z4895,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1821,Z5860,Z1821,Z1821⟩,⟨Z2382,Z6832,Z2382,Z2382⟩⟩,⟨⟨(R u65 Z221 65),Z3372,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1190,(R (R Z4995 u12 12) u76 76),Z1190,Z1190⟩,⟨Z1957,Z6092,Z1957,Z1957⟩,⟨(R u113 Z2557 113),Z7207,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z354,Z3649,Z354,Z354⟩,⟨(R Z1386 u19 19),Z5164,(R Z1386 u19 19),(R Z1386 u19 19)⟩,⟨Z2145,Z6284,Z2145,Z2145⟩,⟨Z2787,Z7777,Z2787,Z2787⟩⟩,⟨⟨Z550,Z3877,Z550,Z550⟩,⟨(R u93 Z1532 93),(R (R Z5517 u56 56) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2248,Z6584,Z2248,Z2248⟩,Z3018⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3211,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u83 (R Z988 u81 81) 83),(R (R Z4920 u12 12) u76 76),(R u83 (R Z988 u81 81) 83),(R u83 (R Z988 u81 81) 83)⟩,⟨Z1837,Z5976,Z1837,Z1837⟩,⟨(R Z2433 u103 103),Z6887,(R Z2433 u103 103),(R Z2433 u103 103)⟩⟩,⟨⟨Z269,Z3454,Z269,Z269⟩,⟨(R u29 Z1267 29),(R (R Z5015 u12 12) u76 76),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1976,Z6140,Z1976,Z1976⟩,⟨(R u113 (R u83 Z2614 83) 113),Z7513,(R u113 (R u83 Z2614 83) 113),(R u113 (R u83 Z2614 83) 113)⟩⟩,⟨⟨(R u80 Z390 80),Z3729,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R (R Z1434 u12 12) u20 20),Z5219,(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨Z2175,Z6384,Z2175,Z2175⟩,⟨(R u49 Z2907 49),Z7840,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4740 u12 12) u76 76),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1581 93),(R (R Z5583 u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2282,Z6616,Z2282,Z2282⟩,Z3042⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u128 Z3303 128),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1082 93),(R (R Z4956 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1859,Z6012,Z1859,Z1859⟩,⟨(R u128 (R u80 Z2481 80) 128),Z7017,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨Z291,Z3547,Z291,Z291⟩,⟨Z1328,(R (R (R (R Z5043 u12 12) u56 56) u76 76) u120 120),Z1328,Z1328⟩,⟨Z2030,Z6194,Z2030,Z2030⟩,⟨(R u84 Z2670 84),Z7544,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z466,Z3767,Z466,Z466⟩,⟨(R u29 Z1476 29),(R (R Z5308 u56 56) u120 120),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2197,Z6512,Z2197,Z2197⟩,Z2967⟩,⟨⟨(R Z746 u16 16),Z4769,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1712,Z5669,Z1712,Z1712⟩,⟨(R u109 Z2316 109),Z6658,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3062⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3325,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1139,(R (R Z4977 u12 12) u76 76),Z1139,Z1139⟩,⟨(R u109 Z1917 109),Z6060,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2525 49),Z7118,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u39 Z320 39),Z3614,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1353,(R (R Z5098 u56 56) u120 120),Z1353,Z1353⟩,⟨(R (R Z2080 u103 103) u120 120),Z6228,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z2754,Z7725,Z2754,Z2754⟩⟩,⟨⟨(R Z507 u76 76),Z3830,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1498 93),Z5464,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2230,Z6548,Z2230,Z2230⟩,Z2991⟩,⟨⟨(R u80 Z818 80),Z4825,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R Z1763 u97 97),(R (R Z5784 u56 56) u120 120),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u45 Z2333 45),Z6696,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3158,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z927,(R (R Z4904 u12 12) u76 76),Z927,Z927⟩,⟨Z1825,Z5931,Z1825,Z1825⟩,⟨(R u45 Z2386 45),Z6842,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3385,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1198 u88 88),(R (R Z5000 u12 12) u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1963,Z6104,Z1963,Z1963⟩,⟨(R u49 Z2576 49),Z7285,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z360,Z3680,Z360,Z360⟩,⟨(R u83 Z1400 83),Z5177,(R u83 Z1400 83),(R u83 Z1400 83)⟩,⟨Z2152,Z6364,Z2152,Z2152⟩,⟨(R u39 Z2807 39),Z7799,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z556,Z3881,Z556,Z556⟩,⟨(R u93 Z1536 93),Z5525,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2263,Z6592,Z2263,Z2263⟩,Z3026⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u128 Z3242 128),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 (R u83 Z1023 83) 84),(R (R Z4926 u12 12) u76 76),(R u84 (R u83 Z1023 83) 84),(R u84 (R u83 Z1023 83) 84)⟩,⟨Z1847,Z5992,Z1847,Z1847⟩,⟨(R Z2457 u16 16),Z6925,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z276,Z3462,Z276,Z276⟩,⟨(R u93 Z1287 93),(R (R Z5020 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1985 39),Z6148,(R u39 Z1985 39),(R u39 Z1985 39)⟩,⟨Z2628,Z7523,Z2628,Z2628⟩⟩,⟨⟨(R Z402 u88 88),Z3735,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u84 Z1441 84),Z5240,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2179,Z6392,Z2179,Z2179⟩,(R u113 Z2933 113)⟩,⟨⟨Z671,(R (R Z4745 u12 12) u76 76),Z671,Z671⟩,⟨(R u93 Z1591 93),Z5607,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2292 u76 76),Z6624,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3046⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u128 (R Z3312 u120 120) 128),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1098 24),(R (R (R (R Z4962 u12 12) u56 56) u76 76) u120 120),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1863,Z6020,Z1863,Z1863⟩,⟨(R u49 Z2496 49),Z7045,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z295,Z3564,Z295,Z295⟩,⟨Z1335,(R (R (R (R Z5047 u12 12) u56 56) u76 76) u120 120),Z1335,Z1335⟩,⟨(R u39 Z2035 39),Z6202,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u49 Z2682 49),Z7554,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z480 u12 12),Z3793,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u93 Z1486 93),(R (R Z5427 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2209,Z6520,Z2209,Z2209⟩,Z2976⟩,⟨⟨(R u80 Z756 80),Z4781,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R Z1736 u33 33),Z5736,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u109 Z2320 109),Z6666,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3072⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z3331,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R Z1143 u88 88),(R (R Z4981 u12 12) u76 76),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1936,Z6068,Z1936,Z1936⟩,⟨(R u49 Z2529 49),Z7130,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z331,Z3619,Z331,Z331⟩,⟨Z1357,(R (R Z5123 u56 56) u120 120),Z1357,Z1357⟩,⟨(R u45 Z2084 45),Z6254,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2769,Z7735,Z2769,Z2769⟩⟩,⟨⟨(R Z511 u76 76),Z3850,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1503 29),Z5476,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2234,Z6556,Z2234,Z2234⟩,Z2995⟩,⟨⟨(R u80 (R Z825 u76 76) 80),Z4849,(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨(R u39 Z1783 39),(R (R Z5798 u56 56) u120 120),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u45 Z2337 45),Z6720,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3183,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 (R u83 Z967 83) 84),(R (R Z4910 u12 12) u76 76),(R u84 (R u83 Z967 83) 84),(R u84 (R u83 Z967 83) 84)⟩,⟨Z1829,Z5956,Z1829,Z1829⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6856,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨Z256,Z3413,Z256,Z256⟩,⟨(R u24 Z1215 24),(R (R Z5005 u12 12) u76 76),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z1967,Z6116,Z1967,Z1967⟩,⟨(R u49 Z2587 49),Z7314,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u24 Z372 24),Z3704,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u83 Z1404 83),Z5190,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2162,Z6370,Z2162,Z2162⟩,⟨(R (R Z2834 u103 103) u120 120),Z7806,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R Z560 u76 76),Z3885,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1556 29),Z5540,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2269,Z6602,Z2269,Z2269⟩,Z3031⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3263,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1031 84),(R (R (R (R Z4933 u12 12) u56 56) u76 76) u120 120),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1851,Z6000,Z1851,Z1851⟩,⟨(R (R Z2461 u16 16) u64 64),Z6953,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z283,Z3488,Z283,Z283⟩,⟨(R Z1304 u81 81),(R (R Z5026 u12 12) u76 76),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u39 Z1993 39),Z6158,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R Z2652 u20 20),Z7533,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u65 Z434 65),Z3758,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 Z1448 84),(R (R Z5273 u56 56) u120 120),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2183,Z6496,Z2183,Z2183⟩,Z2946⟩,⟨⟨(R u80 Z708 80),(R (R Z4749 u12 12) u76 76),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1595 93),Z5615,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2298 45),Z6636,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3050⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u128 (R Z3316 u120 120) 128),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1107 24),(R (R Z4966 u12 12) u76 76),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1867,Z6032,Z1867,Z1867⟩,⟨(R u113 Z2508 113),Z7086,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z299,Z3582,Z299,Z299⟩,⟨Z1343,(R (R Z5054 u12 12) u76 76),Z1343,Z1343⟩,⟨Z2048,Z6210,Z2048,Z2048⟩,⟨(R u113 Z2719 113),Z7706,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z491,Z3799,Z491,Z491⟩,⟨(R u93 Z1490 93),Z5436,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2219,Z6528,Z2219,Z2219⟩,Z2983⟩,⟨⟨Z776,Z4804,Z776,Z776⟩,⟨Z1753,Z5752,Z1753,Z1753⟩,⟨(R u109 Z2324 109),Z6680,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u128 Z3079 128)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3339,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1147 u88 88),(R (R Z4986 u12 12) u76 76),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1943,Z6076,Z1943,Z1943⟩,⟨(R u113 Z2549 113),Z7146,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z343,Z3635,Z343,Z343⟩,⟨Z1363,Z5137,Z1363,Z1363⟩,⟨(R u109 Z2115 109),Z6262,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2779,Z7746,Z2779,Z2779⟩⟩,⟨⟨Z530,Z3857,Z530,Z530⟩,⟨(R u29 Z1507 29),Z5493,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2238,Z6564,Z2238,Z2238⟩,Z2999⟩,⟨⟨Z883,Z4862,Z883,Z883⟩,⟨Z1811,(R (R Z5811 u56 56) u120 120),Z1811,Z1811⟩,⟨(R u109 Z2357 109),Z6740,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u128 Z3096 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u45 (R u29 Z3121 29) 45),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z920 84),Z4887,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1818,(R (R Z5849 u56 56) u120 120),Z1818,Z1818⟩,⟨(R u109 Z2364 109),Z6798,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z194,Z3355,Z194,Z194⟩,⟨Z1164,(R (R Z4991 u12 12) u76 76),Z1164,Z1164⟩,⟨Z1953,Z6086,Z1953,Z1953⟩,⟨(R u113 Z2554 113),Z7180,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z351 u103 103),Z3644,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1376,Z5155,Z1376,Z1376⟩,⟨(R Z2133 u97 97),Z6274,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R Z2784 u120 120),Z7770,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z535 u12 12),Z3873,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1528 93),Z5508,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2243,Z6578,Z2243,Z2243⟩,Z3009⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u128 Z3199 128),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 (R u83 Z972 83) 84),(R (R (R (R Z4917 u12 12) u56 56) u76 76) u120 120),(R u84 (R u83 Z972 83) 84),(R u84 (R u83 Z972 83) 84)⟩,⟨Z1834,Z5966,Z1834,Z1834⟩,⟨(R u109 Z2420 109),Z6865,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z265,Z3430,Z265,Z265⟩,⟨(R (R u24 (R Z1227 u20 20) 24) u56 56),(R (R Z5011 u12 12) u76 76),(R (R u24 (R Z1227 u20 20) 24) u56 56),(R (R u24 (R Z1227 u20 20) 24) u56 56)⟩,⟨Z1973,Z6134,Z1973,Z1973⟩,⟨(R u113 (R u83 Z2605 83) 113),Z7356,(R u113 (R u83 Z2605 83) 113),(R u113 (R u83 Z2605 83) 113)⟩⟩,⟨⟨(R u80 Z384 80),Z3716,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1417,Z5215,Z1417,Z1417⟩,⟨Z2171,Z6378,Z2171,Z2171⟩,⟨(R Z2839 u103 103),Z7825,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z618,(R (R Z4737 u12 12) u76 76),Z618,Z618⟩,⟨(R u29 Z1568 29),(R (R Z5573 u56 56) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2276,Z6610,Z2276,Z2276⟩,Z3037⟩⟩,⟨⟨⟨Z88,(R u128 Z3297 128),Z88,Z88⟩,⟨(R u93 Z1070 93),(R (R Z4953 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1856,Z6006,Z1856,Z1856⟩,⟨(R u128 Z2478 128),Z7011,(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨Z288,Z3496,Z288,Z288⟩,⟨Z1322,(R (R Z5039 u12 12) u76 76),Z1322,Z1322⟩,⟨(R u39 Z1999 39),Z6178,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u84 Z2664 84),Z7541,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z455,Z3763,Z455,Z455⟩,⟨(R Z1462 u76 76),Z5297,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2188,Z6506,Z2188,Z2188⟩,Z2962⟩,⟨⟨Z715,(R (R Z4764 u56 56) u120 120),Z715,Z715⟩,⟨(R u80 Z1644 80),Z5651,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u109 Z2313 109),Z6648,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3056⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z3321,(R u83 (R u65 Z130 65) 83),(R u83 (R u65 Z130 65) 83)⟩,⟨Z1127,(R (R Z4973 u12 12) u76 76),Z1127,Z1127⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6046,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2522,Z7091,Z2522,Z2522⟩⟩,⟨⟨Z314,Z3591,Z314,Z314⟩,⟨Z1350,Z5089,Z1350,Z1350⟩,⟨(R (R Z2077 u103 103) u120 120),Z6222,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2742,Z7716,Z2742,Z2742⟩⟩,⟨⟨Z504,Z3823,Z504,Z504⟩,⟨(R u93 Z1495 93),Z5445,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2224,Z6542,Z2224,Z2224⟩,Z2988⟩,⟨⟨(R u80 Z812 80),Z4816,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R Z1760 u97 97),Z5776,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u45 Z2330 45),Z6690,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u128 Z3084 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u109 (R u93 Z3147 93) 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z924 84),(R (R Z4898 u56 56) u120 120),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1822,Z5875,Z1822,Z1822⟩,⟨(R u45 Z2383 45),Z6839,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3373,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u83 Z1191 83),(R (R Z4996 u12 12) u76 76),(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨Z1960,Z6094,Z1960,Z1960⟩,⟨(R u113 Z2558 113),Z7209,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u24 Z356 24),Z3651,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u83 Z1394 83),(R (R Z5174 u56 56) u120 120),(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨Z2146,Z6358,Z2146,Z2146⟩,⟨(R u39 Z2801 39),Z7789,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z551,Z3878,Z551,Z551⟩,⟨(R u93 Z1533 93),Z5518,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2253,Z6586,Z2253,Z2253⟩,Z3021⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3232 u64 64),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 (R u83 Z1017 83) 84),(R (R Z4922 u12 12) u76 76),(R u84 (R u83 Z1017 83) 84),(R u84 (R u83 Z1017 83) 84)⟩,⟨Z1838,Z5986,Z1838,Z1838⟩,⟨Z2435,Z6893,Z2435,Z2435⟩⟩,⟨⟨Z270,Z3456,Z270,Z270⟩,⟨(R Z1278 u17 17),(R (R (R (R Z5017 u12 12) u56 56) u76 76) u120 120),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨(R u39 Z1980 39),Z6142,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u113 Z2615 113),Z7514,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z392,Z3730,Z392,Z392⟩,⟨(R (R Z1437 u12 12) u20 20),Z5220,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨Z2176,Z6386,Z2176,Z2176⟩,⟨(R u113 Z2921 113),Z7844,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4741 u12 12) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1582 93),Z5588,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2285,Z6618,Z2285,Z2285⟩,Z3043⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u128 Z3306 128),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1083 93),(R (R Z4957 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1860,Z6014,Z1860,Z1860⟩,⟨(R u49 Z2490 49),Z7019,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z292,Z3548,Z292,Z292⟩,⟨Z1329,(R (R Z5044 u12 12) u76 76),Z1329,Z1329⟩,⟨(R u39 Z2031 39),Z6196,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u84 Z2674 84),Z7546,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z469,Z3769,Z469,Z469⟩,⟨(R u29 Z1483 29),(R (R Z5309 u56 56) u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2198,Z6514,Z2198,Z2198⟩,Z2970⟩,⟨⟨(R Z747 u16 16),Z4774,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1733 u33 33),(R (R Z5689 u56 56) u120 120),(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u109 Z2317 109),Z6660,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3066⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3326,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1140,(R (R Z4978 u12 12) u76 76),Z1140,Z1140⟩,⟨(R (R Z1920 u97 97) u103 103),Z6062,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u49 Z2526 49),Z7120,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z321,Z3615,Z321,Z321⟩,⟨Z1354,Z5108,Z1354,Z1354⟩,⟨(R (R Z2081 u103 103) u120 120),Z6238,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R Z2756 u56 56),Z7730,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z508 u76 76),Z3843,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1499 93),Z5466,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2231,Z6550,Z2231,Z2231⟩,Z2992⟩,⟨⟨(R u80 Z819 80),Z4839,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1765,(R (R Z5785 u56 56) u120 120),Z1765,Z1765⟩,⟨(R u45 Z2334 45),Z6702,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u128 Z3089 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3179 u64 64),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z928,(R (R Z4906 u12 12) u76 76),Z928,Z928⟩,⟨Z1826,Z5935,Z1826,Z1826⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6848,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z244,Z3388,Z244,Z244⟩,⟨(R u24 Z1203 24),(R (R Z5001 u12 12) u76 76),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1964,Z6106,Z1964,Z1964⟩,⟨(R u49 Z2577 49),Z7311,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u24 Z363 24),Z3684,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u83 Z1401 83),Z5180,(R u83 Z1401 83),(R u83 Z1401 83)⟩,⟨Z2154,Z6366,Z2154,Z2154⟩,⟨(R Z2809 u56 56),Z7800,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z557,Z3882,Z557,Z557⟩,⟨Z1553,Z5533,Z1553,Z1553⟩,⟨(R Z2266 u12 12),Z6594,(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3028⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u128 Z3243 128),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 (R u83 Z1024 83) 84),(R (R Z4927 u12 12) u76 76),(R u84 (R u83 Z1024 83) 84),(R u84 (R u83 Z1024 83) 84)⟩,⟨Z1848,Z5994,Z1848,Z1848⟩,⟨(R (R Z2458 u16 16) u64 64),Z6950,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z277,Z3463,Z277,Z277⟩,⟨(R u93 Z1292 93),(R (R Z5022 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1987 39),Z6150,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R Z2649 u56 56),Z7525,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z406,Z3738,Z406,Z406⟩,⟨Z1443,Z5244,Z1443,Z1443⟩,⟨Z2180,Z6394,Z2180,Z2180⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z693 u16 16),(R (R Z4746 u12 12) u76 76),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1592 93),Z5611,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2293 u76 76),Z6630,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3047⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u128 Z3313 128),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1099 24),(R (R Z4963 u12 12) u76 76),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1864,Z6022,Z1864,Z1864⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7054,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z296,Z3566,Z296,Z296⟩,⟨Z1336,(R (R (R (R Z5051 u12 12) u56 56) u76 76) u120 120),Z1336,Z1336⟩,⟨(R u39 Z2039 39),Z6204,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u113 Z2708 113),Z7559,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z481 u12 12),Z3794,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u93 Z1487 93),Z5430,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2212,Z6522,Z2212,Z2212⟩,Z2978⟩,⟨⟨(R u80 Z757 80),Z4782,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R Z1737 u33 33),Z5744,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u109 Z2321 109),Z6668,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3073 u64 64)⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3333,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R Z1144 u88 88),(R (R Z4982 u12 12) u76 76),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1937,Z6070,Z1937,Z1937⟩,⟨(R u49 Z2530 49),Z7135,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z332,Z3620,Z332,Z332⟩,⟨Z1358,Z5131,Z1358,Z1358⟩,⟨(R u45 Z2090 45),Z6256,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2770,Z7741,Z2770,Z2770⟩⟩,⟨⟨Z512,Z3852,Z512,Z512⟩,⟨(R u29 Z1504 29),(R (R Z5477 u56 56) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2235,Z6558,Z2235,Z2235⟩,Z2996⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4855 u56 56) u120 120),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R Z1789 u33 33),Z5799,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u45 Z2338 45),Z6723,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u128 Z3195 128),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 (R u83 Z968 83) 84),(R (R Z4911 u12 12) u76 76),(R u84 (R u83 Z968 83) 84),(R u84 (R u83 Z968 83) 84)⟩,⟨Z1830,Z5958,Z1830,Z1830⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6857,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨Z257,Z3417,Z257,Z257⟩,⟨(R u24 (R Z1222 u20 20) 24),(R (R Z5006 u12 12) u76 76),(R u24 (R Z1222 u20 20) 24),(R u24 (R Z1222 u20 20) 24)⟩,⟨Z1968,Z6126,Z1968,Z1968⟩,⟨(R u49 Z2589 49),Z7318,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3706,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u83 Z1406 83),Z5191,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨Z2164,Z6371,Z2164,Z2164⟩,⟨(R Z2835 u120 120),Z7810,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z561 u76 76),Z3886,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1557 29),Z5545,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2270,Z6603,Z2270,Z2270⟩,Z3032⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u128 Z3291 128),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1035 84),(R (R Z4934 u12 12) u76 76),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1852,Z6001,Z1852,Z1852⟩,⟨(R u128 Z2469 128),Z6984,(R u128 Z2469 128),(R u128 Z2469 128)⟩⟩,⟨⟨Z284,Z3489,Z284,Z284⟩,⟨Z1307,(R (R Z5027 u12 12) u76 76),Z1307,Z1307⟩,⟨(R u39 Z1994 39),Z6160,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R (R Z2653 u20 20) u56 56),Z7536,(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩⟩,⟨⟨(R u65 Z440 65),Z3759,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 Z1450 84),Z5283,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2184,Z6498,Z2184,Z2184⟩,Z2952⟩,⟨⟨(R u80 Z709 80),(R (R Z4750 u12 12) u76 76),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1606,Z5616,Z1606,Z1606⟩,⟨(R u45 Z2299 45),Z6638,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3051⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),Z3317,(R u83 (R u65 Z126 65) 83),(R u83 (R u65 Z126 65) 83)⟩,⟨(R u24 Z1108 24),(R (R Z4968 u12 12) u76 76),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1868,Z6034,Z1868,Z1868⟩,⟨(R u113 Z2511 113),Z7087,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z300,Z3585,Z300,Z300⟩,⟨Z1344,(R (R Z5055 u12 12) u76 76),Z1344,Z1344⟩,⟨(R Z2056 u56 56),Z6212,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u113 Z2720 113),Z7709,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z492,Z3800,Z492,Z492⟩,⟨(R u93 Z1491 93),Z5438,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2220,Z6534,Z2220,Z2220⟩,Z2984⟩,⟨⟨(R u80 Z805 80),Z4806,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1754,(R (R Z5757 u56 56) u120 120),Z1754,Z1754⟩,⟨(R u109 Z2325 109),Z6681,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3080⟩⟩,⟨⟨⟨Z180,Z3341,Z180,Z180⟩,⟨Z1148,(R (R (R (R Z4987 u12 12) u56 56) u76 76) u120 120),Z1148,Z1148⟩,⟨Z1945,Z6078,Z1945,Z1945⟩,⟨(R u113 Z2550 113),Z7149,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z347,Z3637,Z347,Z347⟩,⟨Z1364,Z5148,Z1364,Z1364⟩,⟨(R u109 Z2116 109),Z6264,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2780,Z7748,Z2780,Z2780⟩⟩,⟨⟨Z531,Z3860,Z531,Z531⟩,⟨(R u29 Z1508 29),Z5500,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2239,Z6570,Z2239,Z2239⟩,Z3002⟩,⟨⟨(R (R Z904 u17 17) u20 20),(R (R Z4864 u56 56) u120 120),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z5812 u56 56) u120 120),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u109 Z2360 109),Z6741,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u128 Z3097 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40957 ok40957)
