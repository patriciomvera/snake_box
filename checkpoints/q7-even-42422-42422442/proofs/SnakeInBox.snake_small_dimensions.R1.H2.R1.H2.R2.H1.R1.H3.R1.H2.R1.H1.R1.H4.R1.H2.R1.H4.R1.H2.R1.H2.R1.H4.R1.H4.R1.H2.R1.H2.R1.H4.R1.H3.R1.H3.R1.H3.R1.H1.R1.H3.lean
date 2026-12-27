import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s22789 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539325) (lf 90117) (lf 90117)) (node (lf 100617059360903) (lf 810743601713020974) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953559217) (lf 1130494775867523092) (lf 12953559217) (lf 12953559217)) (node (lf 128108407095464) (lf 8707908128071660404772) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 1006739467) (lf 783720904101576748) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488437388) (lf 98967723868206) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15906480269) (lf 1130522265537675312) (lf 15906480269) (lf 15906480269)) (lf 1135041812513849524)) (node (node (lf 12013723795) (lf 6420241635954756255760) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593337380) (lf 138550679928886) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106603593) (lf 1098953083653832712) (lf 48934106603593) (lf 48934106603593)) (lf 3227913)) (node (node (lf 10478164980977407000588) (lf 9297942725255005323292) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1548467) (lf 792718755695558664) (lf 1548467) (lf 1548467)) (node (lf 876645) (lf 8560262104693537964044) (lf 876645) (lf 876645)) (lf 3391803))) (node (node (node (lf 1409359877) (lf 1008895936393117712) (lf 1409359877) (lf 1409359877)) (node (lf 97318121808009) (lf 13691584588) (lf 97318121808009) (lf 97318121808009)) (node (lf 1026932878649892996) (lf 738675561106538518) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 110016824881924623227781164) (lf 8560172052492199690288) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 95118293049483) (lf 1135002774548742190) (lf 95118293049483) (lf 95118293049483)) (node (lf 104465417232554) (lf 9298059828740921819182) (lf 104465417232554) (lf 104465417232554)) (node (lf 16309215443) (lf 1062950677531951160) (lf 16309215443) (lf 16309215443)) (lf 1144050111280365750)) (node (node (lf 810733704834072708) (lf 95667175669776) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9002839869819446395028) (lf 116561655005256) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123159866671304) (lf 8707610875103090622472) (lf 123159866671304) (lf 123159866671304)) (lf 3391763)) (node (node (lf 12953313437) (lf 9371864809538799108124) (lf 12953313437) (lf 12953313437)) (node (lf 4362575925) (lf 1107970729612066824) (lf 4362575925) (lf 4362575925)) (node (lf 1925283) (lf 972878680487821326) (lf 1925283) (lf 1925283)) (lf 3440973))) (node (node (node (lf 11074183301) (lf 89620667564060) (lf 11074183301) (lf 11074183301)) (node (lf 3154485291) (lf 9297942734051098345516) (lf 3154485291) (lf 3154485291)) (node (lf 1646789) (lf 1130538756467507222) (lf 1646789) (lf 1646789)) (node (lf 69826438324271) (lf 972885279034245188) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 25839664226315) (lf 1144024264971190339) (lf 25839664226315) (lf 25839664226315)) (node (lf 11216124835161333661712) (lf 9298167915131978907694) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 102762974726248130400518164) (lf 1044953871208480856) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1139548161054703836)) (node (node (lf 118209782145171) (lf 918813496337596432) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802102669463) (lf 9372081008709192351820) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510321749) (lf 7969876220142187741192) (lf 6510321749) (lf 6510321749)) (lf 3178789)) (node (node (lf 319523) (lf 7527046288075924013086) (lf 319523) (lf 319523)) (node (lf 16980091061) (lf 972862741059141644) (lf 16980091061) (lf 16980091061)) (node (lf 15638241445) (lf 9002749779680795328532) (lf 15638241445) (lf 15638241445)) (lf 3408225))) (node (node (node (lf 1368199) (lf 1134993975838007326) (lf 1368199) (lf 1368199)) (node (lf 90673421184014633310388236) (lf 9371864818334892130348) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14564270217) (lf 1130511269750145062) (lf 14564270217) (lf 14564270217)) (lf 16443662547)) (node (node (lf 1225005488064806920) (lf 16912449603) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 3691421747) (lf 9371954894725486215220) (lf 3691421747) (lf 3691421747)) (node (lf 9003002018649834291348) (lf 1130537662727225452) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 8523751489)) (node (node (lf 5973155849) (lf 774711505353801756) (lf 5973155849) (lf 5973155849)) (node (lf 106115288719541) (lf 139653010145376) (lf 106115288719541) (lf 106115288719541)) (node (lf 14832803997) (lf 6789068428839538032652) (lf 14832803997) (lf 14832803997)) (lf 3359023)) (node (node (lf 125905424130181) (lf 8265105202209998159902) (lf 125905424130181) (lf 125905424130181)) (node (lf 12953575599) (lf 138000520839182) (lf 12953575599) (lf 12953575599)) (node (lf 15638257831) (lf 7969876227838769135638) (lf 15638257831) (lf 15638257831)) (lf 3285391)))) (node (node (node (node (lf 1138821) (lf 3506559) (lf 1138821) (lf 1138821)) (node (lf 8486322024707295297670) (lf 954858789789138990) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 614467) (lf 1130504671472320532) (lf 614467) (lf 614467)) (node (lf 15906726059) (lf 8707655927592038826022) (lf 15906726059) (lf 15906726059))) (node (node (lf 93468824273035) (lf 864785697394393132) (lf 93468824273035) (lf 93468824273035)) (node (lf 61026184060967) (lf 819750797209681966) (lf 61026184060967) (lf 61026184060967)) (node (lf 1843405) (lf 1130533260654116912) (lf 1843405) (lf 1843405)) (lf 2023543)) (node (node (lf 1946329107) (lf 7822194185559232315408) (lf 1946329107) (lf 1946329107)) (node (lf 99517816152213) (lf 112163071557696) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973401673) (lf 7969660047360073564168) (lf 5973401673) (lf 5973401673)) (lf 3490059)) (node (node (lf 12684861589) (lf 9297969746852769595420) (lf 12684861589) (lf 12684861589)) (node (lf 1564851) (lf 882790748243132424) (lf 1564851) (lf 1564851)) (node (lf 942183) (lf 1044912086746726412) (lf 942183) (lf 942183)) (lf 3375425))) (node (node (node (lf 2483134469) (lf 9664225296) (lf 2483134469) (lf 2483134469)) (node (lf 128104447385737) (lf 15033761888) (lf 128104447385737) (lf 128104447385737)) (node (lf 1646727) (lf 828744803063103510) (lf 1646727) (lf 1646727)) (node (lf 139104127590605) (lf 8707836077074692112432) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 112710479126669) (lf 12080930868) (lf 112710479126669) (lf 112710479126669)) (node (lf 35737416622125) (lf 8265060175009817395246) (lf 35737416622125) (lf 35737416622125)) (node (lf 1744981) (lf 1130537659237564472) (lf 1744981) (lf 1744981)) (lf 9372058511608756486326)) (node (node (lf 7822230220957683957892) (lf 7822230214356251344912) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339772796967) (lf 139651399532616) (lf 31339772796967) (lf 31339772796967)) (node (lf 778323) (lf 7231916385199915925512) (lf 778323) (lf 778323)) (lf 3490073)) (node (node (lf 15101075615) (lf 117658213859356) (lf 15101075615) (lf 15101075615)) (node (lf 4094074909) (lf 1130484879725854732) (lf 4094074909) (lf 4094074909)) (node (lf 7315726437) (lf 118754638495758) (lf 7315726437) (lf 7315726437)) (lf 3375445))) (node (node (node (lf 1105927) (lf 1134996726765027356) (lf 1105927) (lf 1105927)) (node (lf 11745452171) (lf 9297969755648862617644) (lf 11745452171) (lf 11745452171)) (node (lf 1777865) (lf 828752501791981604) (lf 1777865) (lf 1777865)) (node (lf 7584211053) (lf 1062968266698096728) (lf 7584211053) (lf 7584211053))) (node (node (lf 81604190059559036492267526) (lf 14228414548) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 106114751783081) (lf 139649654702126) (lf 106114751783081) (lf 106114751783081)) (node (lf 121510599237781) (lf 118757658574936) (lf 121510599237781) (lf 121510599237781)) (lf 9335178535360133824700)) (node (node (lf 963870386419851410) (lf 116557896908816) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 7010591510958326464662) (lf 14227996756) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241820749) (lf 9002983960264349253640) (lf 6241820749) (lf 6241820749)) (lf 3309861)) (node (node (lf 1466531) (lf 95668115193886) (lf 1466531) (lf 1466531)) (node (lf 1564735) (lf 1130533258238197772) (lf 1564735) (lf 1564735)) (node (lf 16443547845) (lf 7969822183543728963604) (lf 16443547845) (lf 16443547845)) (lf 3309923))) (node (node (node (lf 9740205138888510980100) (lf 95668787241006) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318390292621) (lf 1008900882047959084) (lf 97318390292621) (lf 97318390292621)) (node (lf 5167996939) (lf 1062940781927301158) (lf 5167996939) (lf 5167996939)) (lf 68727329415253)) (node (node (lf 11879456909) (lf 1144052852273938499) (lf 11879456909) (lf 11879456909)) (node (lf 12282405043) (lf 139650057355316) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151126) (lf 138005084799086) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8389402689)) (node (node (lf 1261056277933621256) (lf 92369446633500) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 864792845495992488) (lf 139654889193596) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6510338135) (lf 7969669056758351577100) (lf 6510338135) (lf 6510338135)) (lf 3178801)) (node (node (lf 8412526037914533249156) (lf 123155906297886) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819292319) (lf 118757658394638) (lf 12819292319) (lf 12819292319)) (node (lf 1908841) (lf 9003074039953478221846) (lf 1908841) (lf 1908841)) (lf 3277173)))) (node (node (node (node (lf 1204359) (lf 92369916657680) (lf 1204359) (lf 1204359)) (node (lf 128104447402149) (lf 11678318638) (lf 128104447402149) (lf 128104447402149)) (node (lf 55531042086981) (lf 1044920335634071572) (lf 55531042086981) (lf 55531042086981)) (node (lf 68726792478765) (lf 1062940778907402278) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 42334217674763) (lf 94568939651116) (lf 42334217674763) (lf 42334217674763)) (node (lf 91276186993368266130636814) (lf 8265006131814288850990) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1843345) (lf 1130537658700693552) (lf 1843345) (lf 1843345)) (lf 13798700558169410289718)) (node (node (lf 5704491029) (lf 9297933711458680799248) (lf 5704491029) (lf 5704491029)) (node (lf 101716973625493) (lf 9371909865326282195008) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510288969) (lf 7231799291609604079624) (lf 6510288969) (lf 6510288969)) (lf 3162383)) (node (node (lf 1302559) (lf 105563585773596) (lf 1302559) (lf 1302559)) (node (lf 1466539) (lf 1044920334828765192) (lf 1466539) (lf 1466539)) (node (lf 1892581) (lf 792716001010696206) (lf 1892581) (lf 1892581)) (lf 3547567))) (node (node (node (lf 4630814725) (lf 734173611149213724) (lf 4630814725) (lf 4630814725)) (node (lf 128105521160329) (lf 17047027838) (lf 128105521160329) (lf 128105521160329)) (node (lf 1892487) (lf 1044920335768289302) (lf 1892487) (lf 1892487)) (node (lf 1135037413930598604) (lf 9076897059339120836656) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 112711552835717) (lf 12214362166) (lf 112711552835717) (lf 112711552835717)) (node (lf 62126769446959) (lf 9371864819434403758126) (lf 62126769446959) (lf 62126769446959)) (node (lf 48933972254741) (lf 1044942876092203076) (lf 48933972254741) (lf 48933972254741)) (lf 1007723)) (node (node (lf 3691175955) (lf 7379562399781945344016) (lf 3691175955) (lf 3691175955)) (node (lf 65424633159703) (lf 9298113888429124780108) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584825608356753915930) (lf 792708308590264328) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3473693)) (node (node (lf 15101075601) (lf 9371954881531346681884) (lf 15101075601) (lf 15101075601)) (node (lf 8389107741) (lf 1130493675819008012) (lf 8389107741) (lf 8389107741)) (node (lf 7315693637) (lf 129749754937358) (lf 7315693637) (lf 7315693637)) (lf 3539285))) (node (node (node (lf 1543626759) (lf 92369916772382) (lf 1543626759) (lf 1543626759)) (node (lf 26941055131685) (lf 8265006130714777223212) (lf 26941055131685) (lf 26941055131685)) (node (lf 14564270217) (lf 1062939682415673380) (lf 14564270217) (lf 14564270217)) (node (lf 7584210993) (lf 9003074085033454960744) (lf 7584210993) (lf 7584210993))) (node (node (lf 9961448981879698046982) (lf 15033720928) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 106114751766673) (lf 8265060178308352278580) (lf 106114751766673) (lf 106114751766673)) (node (lf 134705007206597) (lf 1130533264412213352) (lf 134705007206597) (lf 134705007206597)) (lf 17114808566)) (node (node (lf 3825393685) (lf 9664593936) (lf 3825393685) (lf 3825393685)) (node (lf 9076653869361651826838) (lf 123159664394326) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241755165) (lf 9003074032256896827400) (lf 6241755165) (lf 6241755165)) (lf 3227943)) (node (node (lf 10773348923200854310916) (lf 819742001116659742) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8523358271) (lf 1107970729880502284) (lf 8523358271) (lf 8523358271)) (node (lf 7449944167) (lf 9076861015148939018260) (lf 7449944167) (lf 7449944167)) (lf 3260777))) (node (node (node (lf 110512261177481) (lf 116559507521571) (lf 110512261177481) (lf 110512261177481)) (node (lf 103915728511117) (lf 1135001672419770412) (lf 103915728511117) (lf 103915728511117)) (node (lf 12249124504285601153092) (lf 1098969578946330662) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 13724904574675183108148)) (node (node (lf 1187977) (lf 9371648630159615164432) (lf 1187977) (lf 1187977)) (node (lf 1482805) (lf 954863184077553718) (lf 1482805) (lf 1482805)) (node (lf 14564384919) (lf 7231754255613330292744) (lf 14564384919) (lf 14564384919)) (lf 3195139)) (node (node (lf 221203) (lf 774704905331245084) (lf 221203) (lf 221203)) (node (lf 499763) (lf 85221278072840) (lf 499763) (lf 499763)) (node (lf 6376054815) (lf 6789194529629104635916) (lf 6376054815) (lf 6376054815)) (lf 3391797)) (node (node (lf 10847144912193109418018) (lf 138549069316126) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 17114325151) (lf 10402775054) (lf 17114325151) (lf 17114325151)) (node (lf 1621353597059760200) (lf 7231916400593078714404) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3277175)))) (node (node (node (node (lf 1335443) (lf 864780748316999696) (lf 1335443) (lf 1335443)) (node (lf 101716168335497) (lf 12886278208) (lf 101716168335497) (lf 101716168335497)) (node (lf 117111747322053) (lf 85222084165652) (lf 117111747322053) (lf 117111747322053)) (node (lf 68726792233005) (lf 8707691961886615994416) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 42334217805837) (lf 1008901980485607470) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015240155303) (lf 7527172397661583638574) (lf 105015240155303) (lf 105015240155303)) (node (lf 15101141137) (lf 1130511270958104632) (lf 15101141137) (lf 15101141137)) (lf 140204310323415)) (node (node (lf 117108525670547) (lf 7527055287578597376016) (lf 117108525670547) (lf 117108525670547)) (node (lf 134702322458773) (lf 139650862661696) (lf 134702322458773) (lf 134702322458773)) (node (lf 1008925627905638600) (lf 6789140484234552836104) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3408145)) (node (node (lf 10551960982613777399822) (lf 7822338307344378200092) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 2056363) (lf 85221278859272) (lf 2056363) (lf 2056363)) (node (lf 1925351) (lf 972868784883023886) (lf 1925351) (lf 1925351)) (lf 3342661))) (node (node (node (lf 13221568645) (lf 810737553593761820) (lf 13221568645) (lf 13221568645)) (node (lf 8560118005452542083208) (lf 7822203208151649861676) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 48933166948361) (lf 85222218383382) (lf 48933166948361) (lf 48933166948361)) (node (lf 9298226494919463764140) (lf 9003074058645175894072) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7527046280383705464964) (lf 1135012670153392192) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62125695672337) (lf 963865985285799982) (lf 62125695672337) (lf 62125695672337)) (node (lf 102762974726248130400632900) (lf 107762542297156) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2056427)) (node (node (lf 5838921751) (lf 7822320286348798918672) (lf 5838921751) (lf 5838921751)) (node (lf 93696104730989123407757334) (lf 13691125836) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2056403) (lf 7969822176946659196936) (lf 2056403) (lf 2056403)) (lf 3408159)) (node (node (lf 1008911880251736208) (lf 138548935098396) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 12953559197) (lf 792710508485935116) (lf 12953559197) (lf 12953559197)) (node (lf 6778560549) (lf 6493929535256949604372) (lf 6778560549) (lf 6778560549)) (lf 3473755))) (node (node (node (lf 11208302727) (lf 86868935335966) (lf 11208302727) (lf 11208302727)) (node (lf 59926672416781) (lf 900814490990870572) (lf 59926672416781) (lf 59926672416781)) (node (lf 13490495625) (lf 792724804284579878) (lf 13490495625) (lf 13490495625)) (lf 7584161841)) (node (node (lf 26939175854089) (lf 138549404860528) (lf 26939175854089) (lf 26939175854089)) (node (lf 864788446912544912) (lf 116560312827956) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8117540287063797563540) (lf 1130538761970434152) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 8523849841)) (node (node (lf 5973155863) (lf 139647641436176) (lf 5973155863) (lf 5973155863)) (node (lf 3825655861) (lf 139652339056726) (lf 3825655861) (lf 3825655861)) (node (lf 16980386013) (lf 1044912086343335948) (lf 16980386013) (lf 16980386013)) (lf 3375405)) (node (node (lf 95119098552453) (lf 918821192918990878) (lf 95119098552453) (lf 95119098552453)) (node (lf 4228243487) (lf 90170355646478) (lf 4228243487) (lf 4228243487)) (node (lf 7449927719) (lf 7969786155846221561878) (lf 7449927719) (lf 7449927719)) (lf 3195245))) (node (node (node (lf 900812293645844612) (lf 1376419) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 8707709976289488486564) (lf 9372080991117006307372) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12249124504285601103884) (lf 1130504673351368752) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 139104664461525)) (node (node (lf 1543675923) (lf 783718703803252752) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864357) (lf 123157516910646) (lf 64325255864357) (lf 64325255864357)) (node (lf 16577650839) (lf 9002641686692668473352) (lf 16577650839) (lf 16577650839)) (lf 3449251)) (node (node (lf 1269907) (lf 7527055294175667142684) (lf 1269907) (lf 1269907)) (node (lf 516139) (lf 1130485978969063432) (lf 516139) (lf 516139)) (node (lf 15101305049) (lf 7969822179145682452492) (lf 15101305049) (lf 15101305049)) (lf 3424567)) (node (node (lf 96218610196615) (lf 918828893258481708) (lf 96218610196615) (lf 96218610196615)) (node (lf 106115691389105) (lf 698140415546802196) (lf 106115691389105) (lf 106115691389105)) (node (lf 128108541542600) (lf 792723701753053220) (lf 128108541542600) (lf 128108541542600)) (lf 3391869))))) (node (node (node (node (node (lf 90119) (lf 3359103) (lf 90119) (lf 90119)) (node (lf 127005875364007) (lf 819750800967778350) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953526449) (lf 792718756500865044) (lf 12953526449) (lf 12953526449)) (node (lf 1925227) (lf 9076861023945032040484) (lf 1925227) (lf 1925227))) (node (node (lf 5033287691) (lf 783720897659125804) (lf 5033287691) (lf 5033287691)) (node (lf 1433647) (lf 7379517380278345973806) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 1044931880975925296) (lf 130305886822541) (lf 130305886822541)) (lf 1103514964915290292)) (node (node (lf 14161207443) (lf 7084324422609508073488) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593337364) (lf 139650191573046) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5973401685) (lf 5534689829625983565832) (lf 5973401685) (lf 5973401685)) (lf 3293449)) (node (node (lf 10478164998020038606868) (lf 9371729701549977747484) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1548459) (lf 1130500272620437512) (lf 1548459) (lf 1548459)) (node (lf 942181) (lf 8707836057283482812428) (lf 942181) (lf 942181)) (lf 3506491))) (node (node (node (lf 2483101701) (lf 89619862257680) (lf 2483101701) (lf 2483101701)) (node (lf 128104984289445) (lf 116559507750996) (lf 128104984289445) (lf 128104984289445)) (node (lf 1026937276696404100) (lf 1130494776001740822) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 139104127639757) (lf 8707746005082144538672) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 112710479093899) (lf 1144009973803499566) (lf 112710479093899) (lf 112710479093899)) (node (lf 104465417232550) (lf 9371846805035894243374) (lf 104465417232550) (lf 104465417232550)) (node (lf 14430134419) (lf 1130533261190987832) (lf 14430134419) (lf 14430134419)) (lf 1144050111280234678)) (node (node (lf 954848892909928580) (lf 9297942718657935556624) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9002857884217955877012) (lf 123158724870216) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778333) (lf 747672312316477448) (lf 778333) (lf 778333)) (lf 3375385)) (node (node (lf 15100797085) (lf 8265096193911231774748) (lf 15100797085) (lf 15100797085)) (node (lf 4362575917) (lf 1130538755527983112) (lf 4362575917) (lf 4362575917)) (node (lf 1990819) (lf 1062957271447273486) (lf 1990819) (lf 1990819)) (lf 3457357))) (node (node (node (lf 13221666949) (lf 85769423708188) (lf 13221666949) (lf 13221666949)) (node (lf 3020251147) (lf 7527082324569524437036) (lf 3020251147) (lf 3020251147)) (node (lf 14564270277) (lf 747687708499165220) (lf 14564270277) (lf 14564270277)) (node (lf 69826438291503) (lf 8707908145663846449220) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 25840603766799) (lf 13691543628) (lf 25840603766799) (lf 25840603766799)) (node (lf 97318524526761) (lf 9371954891426951331886) (lf 97318524526761) (lf 97318524526761)) (node (lf 119311307530389) (lf 1130531064315183192) (lf 119311307530389) (lf 119311307530389)) (lf 1139548161054703804)) (node (node (lf 118208171532423) (lf 112159850332176) (lf 118208171532423) (lf 118208171532423)) (node (lf 100617327796375) (lf 117661971955796) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321741) (lf 8707745983091911983112) (lf 6510321741) (lf 6510321741)) (lf 3195173)) (node (node (lf 1351843) (lf 774706004842872862) (lf 1351843) (lf 1351843)) (node (lf 12684992669) (lf 1044920335097200652) (lf 12684992669) (lf 12684992669)) (node (lf 16443613413) (lf 6789194534027151147028) (lf 16443613413) (lf 16443613413)) (lf 3514795))) (node (node (node (lf 1122313) (lf 1144003926154002462) (lf 1122313) (lf 1122313)) (node (lf 90673421238059478307651596) (lf 954857686519414828) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15638012041) (lf 1130522264866586662) (lf 15638012041) (lf 15638012041)) (lf 16443662515)) (node (node (lf 1225005488064790536) (lf 17046986878) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 3557187603) (lf 12080513076) (lf 3557187603) (lf 3557187603)) (node (lf 1761367) (lf 1108015261108060268) (lf 1761367) (lf 1761367)) (lf 8523620417)) (node (node (lf 1261038683465875464) (lf 783718704608559132) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 101717107974313) (lf 16912449648) (lf 101717107974313) (lf 101717107974313)) (node (lf 16980353229) (lf 7969660049559096819724) (lf 16980353229) (lf 16980353229)) (lf 3408175)) (node (node (lf 99517413499013) (lf 117658348077086) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575583) (lf 101165472088078) (lf 12953575583) (lf 12953575583)) (node (lf 2023655) (lf 8707745990788493377558) (lf 2023655) (lf 2023655)) (lf 3342703)))) (node (node (node (node (lf 1204357) (lf 109962102112323) (lf 1204357) (lf 1204357)) (node (lf 97318121824421) (lf 963865989043896366) (lf 97318121824421) (lf 97318121824421)) (node (lf 680003) (lf 882790749048438804) (lf 680003) (lf 680003)) (node (lf 137454793089194) (lf 8707745999584586399782) (lf 137454793089194) (lf 137454793089194))) (node (node (lf 1155085) (lf 900814494413422636) (lf 1155085) (lf 1155085)) (node (lf 61026184060943) (lf 100067235512366) (lf 61026184060943) (lf 61026184060943)) (node (lf 1679505) (lf 96767426019376) (lf 1679505) (lf 1679505)) (lf 69826975031351)) (node (node (lf 29139004465171) (lf 8264916043329066860560) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702322573461) (lf 116561118134336) (lf 134702322573461) (lf 134702322573461)) (node (lf 53332287332425) (lf 8707529810309797806088) (lf 53332287332425) (lf 53332287332425)) (lf 3178765)) (node (node (lf 12684861581) (lf 100066027552796) (lf 12684861581) (lf 12684861581)) (node (lf 1564843) (lf 1130511267736879112) (lf 1564843) (lf 1564843)) (node (lf 843843) (lf 9003056020057410568204) (lf 843843) (lf 843843)) (lf 3408193))) (node (node (node (lf 4630618117) (lf 1134996725959720976) (lf 4630618117) (lf 4630618117)) (node (lf 101716705222793) (lf 1376368) (lf 101716705222793) (lf 101716705222793)) (node (lf 15503909065) (lf 1130504671606538262) (lf 15503909065) (lf 15503909065)) (node (lf 139104127590573) (lf 972874283917967408) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112711552868493) (lf 12080144436) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941189365777) (lf 918829989012013102) (lf 26941189365777) (lf 26941189365777)) (node (lf 48933972369477) (lf 1130538758749208632) (lf 48933972369477) (lf 48933972369477)) (lf 2056315)) (node (node (lf 954862087519248516) (lf 810727105280507920) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 31339772698647) (lf 8265096220299510841420) (lf 31339772698647) (lf 31339772698647)) (node (lf 778315) (lf 7969786148149640167432) (lf 778315) (lf 778315)) (lf 3375389)) (node (node (lf 12953297041) (lf 1008892085954936860) (lf 12953297041) (lf 12953297041)) (node (lf 8389107765) (lf 698140415009931276) (lf 8389107765) (lf 8389107765)) (node (lf 7852597349) (lf 1098997064119549966) (lf 7852597349) (lf 7852597349)) (lf 3391829))) (node (node (node (lf 1006706695) (lf 1134992876326379548) (lf 1006706695) (lf 1006706695)) (node (lf 15772016811) (lf 9371756731943835041836) (lf 15772016811) (lf 15772016811)) (node (lf 1908937) (lf 882795697320525860) (lf 1908937) (lf 1908937)) (node (lf 62129856946225) (lf 9003074076237361938520) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 9961448974183116652550) (lf 14227767363) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 106114751783057) (lf 100067638165556) (lf 106114751783057) (lf 106114751783057)) (node (lf 134704738771141) (lf 138003205701720) (lf 134704738771141) (lf 134704738771141)) (lf 2089087)) (node (node (lf 963870385950048390) (lf 117657408552976) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653869361651925158) (lf 138552693194836) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389369941) (lf 8707908112678497615880) (lf 8389369941) (lf 8389369941)) (lf 3326245)) (node (node (lf 1351717) (lf 98966650126366) (lf 1351717) (lf 1351717)) (node (lf 4362592311) (lf 85221547294732) (lf 4362592311) (lf 4362592311)) (node (lf 16443547813) (lf 9002893894868871446548) (lf 16443547813) (lf 16443547813)) (lf 3342691))) (node (node (node (lf 92918464454791) (lf 98967322124340) (lf 92918464454791) (lf 92918464454791)) (node (lf 103915728511141) (lf 123156845821996) (lf 103915728511141) (lf 103915728511141)) (node (lf 1679437) (lf 1130533259983028262) (lf 1679437) (lf 1679437)) (lf 64329148440629)) (node (node (lf 1187981) (lf 6420169578360718196752) (lf 1187981) (lf 1187981)) (node (lf 12282388627) (lf 105565330604086) (lf 12282388627) (lf 12282388627)) (node (lf 14564384979) (lf 138005219033198) (lf 14564384979) (lf 14564384979)) (lf 7584096321)) (node (node (lf 1269787) (lf 6420241642551826022428) (lf 1269787) (lf 1269787)) (node (lf 105565532897460) (lf 85221278965768) (lf 105565532897460) (lf 105565532897460)) (node (lf 8523620447) (lf 8707538819708075819020) (lf 8523620447) (lf 8523620447)) (lf 3211569)) (node (node (lf 8412526040113556504708) (lf 9371954882630858309662) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325175) (lf 127553751547918) (lf 17114325175) (lf 17114325175)) (node (lf 13282160193960349040712) (lf 9076861016248450646038) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3162487)))) (node (node (node (node (lf 1335431) (lf 774708755769425936) (lf 1335431) (lf 1335431)) (node (lf 101716705222823) (lf 954862088324022324) (lf 101716705222823) (lf 101716705222823)) (node (lf 97926681079912863791333380) (lf 1130531059751780372) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 68727060930637) (lf 9076861025044543668262) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 24740957921293) (lf 11544059948) (lf 24740957921293) (lf 24740957921293)) (node (lf 91277957943850287122169894) (lf 864786793483468846) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15101173961) (lf 1107982275759226928) (lf 15101173961) (lf 15101173961)) (lf 13798732086115580952630)) (node (node (lf 5704687637) (lf 9371720687753653223440) (lf 5704687637) (lf 5704687637)) (node (lf 134702591025317) (lf 123158187999296) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709622509781) (lf 7969669054559328321544) (lf 123709622509781) (lf 123709622509781)) (lf 3211535)) (node (node (lf 10551816850382935736334) (lf 7822320292945868685340) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1466523) (lf 1130531058946473992) (lf 1466523) (lf 1466523)) (node (lf 1925349) (lf 828744798566531086) (lf 1925349) (lf 1925349)) (lf 3178821))) (node (node (node (lf 9463472261) (lf 92369916755996) (lf 9463472261) (lf 9463472261)) (node (lf 6789194545579406164104) (lf 6641611587432091074604) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 126458200129670) (lf 1130531059885998102) (lf 126458200129670) (lf 126458200129670)) (node (lf 1135037413930598572) (lf 8707746009480191049784) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 112711552966797) (lf 105564055928896) (lf 112711552966797) (lf 112711552966797)) (node (lf 62125695688721) (lf 8265096203806836424750) (lf 62125695688721) (lf 62125695688721)) (node (lf 64327403610133) (lf 1130531062973005892) (lf 64327403610133) (lf 64327403610133)) (lf 2072827)) (node (node (lf 2080563207) (lf 864770300809052176) (lf 2080563207) (lf 2080563207)) (node (lf 93694038668630720082395158) (lf 117661435084876) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810643) (lf 9002803816279254106120) (lf 1810643) (lf 1810643)) (lf 3490077)) (node (node (lf 105563720745104) (lf 10469900316) (lf 105563720745104) (lf 105563720745104)) (node (lf 95509714830349899516968988) (lf 747682759690207244) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 7315693605) (lf 1108015258624950286) (lf 7315693605) (lf 7315693605)) (lf 3359063))) (node (node (node (lf 2617368583) (lf 774708756708950046) (lf 2617368583) (lf 2617368583)) (node (lf 24741897609229) (lf 864785693971841068) (lf 24741897609229) (lf 24741897609229)) (node (lf 15638012041) (lf 1130533259848810532) (lf 15638012041) (lf 15638012041)) (node (lf 7584194665) (lf 9076861061328427384936) (lf 7584194665) (lf 7584194665))) (node (node (lf 1187857) (lf 15033172035) (lf 1187857) (lf 1187857)) (node (lf 106114751733905) (lf 918833287546896436) (lf 106114751733905) (lf 106114751733905)) (node (lf 121510330671253) (lf 127553751597160) (lf 121510330671253) (lf 121510330671253)) (lf 140204511772862)) (node (node (lf 5972877333) (lf 1134986279256981520) (lf 5972877333) (lf 5972877333)) (node (lf 9076653868811560468630) (lf 14362214486) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369885) (lf 9076861008551869251592) (lf 8389369885) (lf 8389369885)) (lf 3260711)) (node (node (lf 10773348927598900822020) (lf 100066161770526) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4228309039) (lf 85222083428366) (lf 4228309039) (lf 4228309039)) (node (lf 7986815079) (lf 6493992586751244533782) (lf 7986815079) (lf 7986815079)) (lf 3309929))) (node (node (node (lf 756683911430455428) (lf 123156577386531) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 130304007577741) (lf 1144008871808729132) (lf 130304007577741) (lf 130304007577741)) (node (lf 12249052438445024641036) (lf 1130537658029604902) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 13724936101521842143284)) (node (node (lf 11879456905) (lf 6715326490739862650896) (lf 11879456905) (lf 11879456905)) (node (lf 31339638579237) (lf 8265105215404137693238) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804250415255) (lf 7969624018563054534664) (lf 135804250415255) (lf 135804250415255)) (lf 3219847)) (node (node (lf 221195) (lf 94568469331996) (lf 221195) (lf 221195)) (node (lf 499755) (lf 137997836206088) (lf 499755) (lf 499755)) (node (lf 8523603999) (lf 7969786150348663422988) (lf 8523603999) (lf 8523603999)) (lf 3424565)) (node (node (lf 10847144907794593103878) (lf 139648580960286) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1581121) (lf 16845225998) (lf 1581121) (lf 1581121)) (node (lf 1621357445551800392) (lf 7969786163542802956324) (lf 1621357445551800392) (lf 1621357445551800392)) (lf 3449251)))) (node (node (node (node (lf 729663413244969092) (lf 900799095143424016) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 128105521160359) (lf 13423149128) (lf 128105521160359) (lf 128105521160359)) (node (lf 117111747289221) (lf 137998642298900) (lf 117111747289221) (lf 117111747289221)) (node (lf 110016824881924623630630956) (lf 9002839867066505691184) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 80999653353768227677749252) (lf 95668451278894) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 855780697969082534) (lf 7822320302841473335342) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 123158994157712) (lf 1130522266074546232) (lf 123158994157712) (lf 123158994157712)) (lf 140204310323383)) (node (node (lf 99516339626117) (lf 7822203192758487072784) (lf 99516339626117) (lf 99516339626117)) (node (lf 6936804533563976614036) (lf 7822338331533634011208) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123159866687700) (lf 8707601867903835865096) (lf 123159866687700) (lf 123159866687700)) (lf 3457297)) (node (node (lf 12819095703) (lf 918820093407363100) (lf 12819095703) (lf 12819095703)) (node (lf 2056347) (lf 137997836992520) (lf 2056347) (lf 2056347)) (node (lf 1990887) (lf 882802288551657486) (lf 1990887) (lf 1990887)) (lf 3424585))) (node (node (node (lf 10000375941) (lf 900809546141335580) (lf 10000375941) (lf 10000375941)) (node (lf 8560118009301034123400) (lf 8264925065921484406828) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57729259970569) (lf 137998776516630) (lf 57729259970569) (lf 57729259970569)) (node (lf 1135037413527748780) (lf 9076861034940148318264) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 7527046286980976582794) (lf 1144019869408149568) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 62126769446929) (lf 117659421818926) (lf 62126769446929) (lf 62126769446929)) (node (lf 102762089264516544363790356) (lf 138001863524420) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2072701)) (node (node (lf 30238650327059) (lf 109960827043856) (lf 30238650327059) (lf 30238650327059)) (node (lf 105015777091751) (lf 1144026463994773580) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728667) (lf 8560117987306438590472) (lf 1728667) (lf 1728667)) (lf 3440927)) (node (node (lf 123158188507280) (lf 139648446742556) (lf 123158188507280) (lf 123158188507280)) (node (lf 16980123837) (lf 1130500272888872972) (lf 16980123837) (lf 16980123837)) (node (lf 15906709733) (lf 6789077440436839301140) (lf 15906709733) (lf 15906709733)) (lf 3490139))) (node (node (node (lf 1122439) (lf 10940039198) (lf 1122439) (lf 1122439)) (node (lf 59926403915789) (lf 7822338316140471222316) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906181) (lf 1130500274633703462) (lf 128107668906181) (lf 128107668906181)) (lf 1990771)) (node (node (lf 26939175837705) (lf 139648916504688) (lf 26939175837705) (lf 26939175837705)) (node (lf 864788446912512144) (lf 9298113875234985246772) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 9003002018649834406036) (lf 129752774852716) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 8523849825)) (node (node (lf 3825377289) (lf 9372080975723843518480) (lf 3825377289) (lf 3825377289)) (node (lf 4362543159) (lf 15033303136) (lf 4362543159) (lf 4362543159)) (node (lf 15101304989) (lf 5534689831825006821388) (lf 15101304989) (lf 15101304989)) (lf 3391789)) (node (node (lf 125905692598437) (lf 112160789856286) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523341871) (lf 91269867290638) (lf 8523341871) (lf 8523341871)) (node (lf 7986798631) (lf 7969822184643240591382) (lf 7986798631) (lf 7986798631)) (lf 3244397))) (node (node (node (lf 900812294115631238) (lf 138549740724348) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 8707655931444491223180) (lf 7527082325669036064814) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14832738501) (lf 882802294390292528) (lf 14832738501) (lf 14832738501)) (lf 139104664461493)) (node (node (lf 82814444134824463330082835) (lf 900812294115098640) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 64325255864341) (lf 9298167919530025418806) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108004270019068054) (lf 792708304429236232) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3514795)) (node (node (lf 1269899) (lf 7822203199355556839452) (lf 1269899) (lf 1269899)) (node (lf 417835) (lf 738675560167014408) (lf 417835) (lf 417835)) (node (lf 1843421) (lf 8707691942095406694412) (lf 1843421) (lf 1843421)) (lf 3506487)) (node (node (lf 127005338443943) (lf 954857690277511212) (lf 127005338443943) (lf 127005338443943)) (node (lf 12953575609) (lf 1130485979774369812) (lf 12953575609) (lf 12953575609)) (node (lf 1049465172316979368) (lf 9002803831672416895012) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3416479))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486285992611741450374) (lf 900815594260594734) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 869299194305118384) (lf 1130500273425743892) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7449976939) (lf 7231916401692590342182) (lf 7449976939) (lf 7449976939))) (node (node (lf 80396297311661228071944203) (lf 810742501865848876) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 26941189349415) (lf 7896026214343152943150) (lf 26941189349415) (lf 26941189349415)) (node (lf 1062970472097415308) (lf 1130531061630828592) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 9298262528114529304756)) (node (node (lf 7748434236364146507923) (lf 7379472327789397770256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740197) (lf 109964048269376) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287348809) (lf 6493920521460625080328) (lf 53332287348809) (lf 53332287348809)) (lf 3326217)) (node (node (lf 10478164998020038606860) (lf 7822230220953321111580) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1548443) (lf 828747552714588168) (lf 1548443) (lf 1548443)) (node (lf 827459) (lf 9002983962463372509196) (lf 827459) (lf 827459)) (lf 3277117))) (node (node (node (lf 4630585349) (lf 79172353941520) (lf 4630585349) (lf 4630585349)) (node (lf 101716168319113) (lf 14228455508) (lf 101716168319113) (lf 101716168319113)) (node (lf 1026937276964839556) (lf 792718756635082774) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 139104127639725) (lf 882802291370393648) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 112711552835723) (lf 954862087988478004) (lf 112711552835723) (lf 112711552835723)) (node (lf 104465350082726) (lf 7822338317239982850094) (lf 104465350082726) (lf 104465350082726)) (node (lf 16309182611) (lf 101165472530488) (lf 16309182611) (lf 16309182611)) (lf 1112522164304265398)) (node (node (lf 954862087519248530) (lf 9371729694952907980816) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9002857885867424645268) (lf 13422690376) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 761939) (lf 9002758780282980319240) (lf 761939) (lf 761939)) (lf 3408153)) (node (node (lf 12953313425) (lf 116558702215196) (lf 12953313425) (lf 12953313425)) (node (lf 4362575901) (lf 85221546508300) (lf 4362575901) (lf 4362575901)) (node (lf 1089999768121016482) (lf 1098986069003108366) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3490125))) (node (node (node (lf 13221798021) (lf 10940022812) (lf 13221798021) (lf 13221798021)) (node (lf 11745468587) (lf 7822230229749414133804) (lf 11745468587) (lf 11745468587)) (node (lf 15638012101) (lf 792723704772952100) (lf 15638012101) (lf 15638012101)) (node (lf 13503521126143666995246) (lf 9076861041537218084932) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 25840603750411) (lf 13690830915) (lf 25840603750411) (lf 25840603750411)) (node (lf 106114751783085) (lf 11677859886) (lf 106114751783085) (lf 106114751783085)) (node (lf 134704470319301) (lf 1062968269717995608) (lf 134704470319301) (lf 134704470319301)) (lf 1139548161054572732)) (node (node (lf 819742003734659206) (lf 9298077826646756917264) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135801968418983) (lf 123159530176596) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389402717) (lf 9002893888271801679880) (lf 8389402717) (lf 8389402717)) (lf 3227941)) (node (node (lf 1368227) (lf 94568603549726) (lf 1368227) (lf 1368227)) (node (lf 16980091053) (lf 1130531059214909452) (lf 16980091053) (lf 16980091053)) (node (lf 15906676933) (lf 7969786154746709934100) (lf 15906676933) (lf 15906676933)) (lf 3162467))) (node (node (node (lf 4899020807) (lf 94569275613228) (lf 4899020807) (lf 4899020807)) (node (lf 90673421238059478307602444) (lf 9298113870836938735660) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128107668906121) (lf 1044926383417786406) (lf 128107668906121) (lf 128107668906121)) (lf 16577880275)) (node (node (lf 9731940489) (lf 17046683715) (lf 9731940489) (lf 9731940489)) (node (lf 7717953587) (lf 1135006070466281524) (lf 7717953587) (lf 7717953587)) (node (lf 65426915254295) (lf 1130538762238869612) (lf 65426915254295) (lf 65426915254295)) (lf 8389533793)) (node (node (lf 1261056277933637652) (lf 954855490448949276) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 106115288719529) (lf 17046683760) (lf 106115288719529) (lf 106115288719529)) (node (lf 14832738461) (lf 6493929530858903093260) (lf 14832738461) (lf 14832738461)) (lf 3457327)) (node (node (lf 8412526040113757855906) (lf 9371909846634584522782) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17114341567) (lf 138001057775630) (lf 17114341567) (lf 17114341567)) (node (lf 16577781927) (lf 8560262110191096102934) (lf 16577781927) (lf 16577781927)) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 702640711203520528) (lf 1335429) (lf 1335429)) (node (lf 101716168335525) (lf 1008901985317683246) (lf 101716168335525) (lf 101716168335525)) (node (lf 1613893) (lf 972862741596012564) (lf 1613893) (lf 1613893)) (node (lf 1941613) (lf 972868786359828518) (lf 1941613) (lf 1941613))) (node (node (lf 24740152582155) (lf 918828892922937388) (lf 24740152582155) (lf 24740152582155)) (node (lf 25841409253391) (lf 9371765740242601426990) (lf 25841409253391) (lf 25841409253391)) (node (lf 1843401) (lf 138000521347120) (lf 1843401) (lf 1843401)) (lf 13798732086116386390102)) (node (node (lf 46731190509587) (lf 774698308261478416) (lf 46731190509587) (lf 46731190509587)) (node (lf 103916265447573) (lf 963875880890449984) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510288981) (lf 6493929528659879837704) (lf 6510288981) (lf 6510288981)) (lf 3195149)) (node (node (lf 121506572181645) (lf 7527136358968959959068) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564827) (lf 972862740790706184) (lf 1564827) (lf 1564827)) (node (lf 942187) (lf 1062926485256241164) (lf 942187) (lf 942187)) (lf 3440961))) (node (node (node (lf 2483200005) (lf 1134986279256612880) (lf 2483200005) (lf 2483200005)) (node (lf 128105521225897) (lf 138549740404848) (lf 128105521225897) (lf 128105521225897)) (node (lf 1892567) (lf 882790749182656534) (lf 1892567) (lf 1892567)) (node (lf 130307497500845) (lf 8707908134668730171440) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 95118293049477) (lf 1135006073083625524) (lf 95118293049477) (lf 95118293049477)) (node (lf 62125695688749) (lf 112161863598126) (lf 62125695688749) (lf 62125695688749)) (node (lf 64327135158341) (lf 972885282054144068) (lf 64327135158341) (lf 64327135158341)) (lf 1024123)) (node (node (lf 1237015) (lf 98965710602256) (lf 1237015) (lf 1237015)) (node (lf 65424767508519) (lf 954875278705459276) (lf 65424767508519) (lf 65424767508519)) (node (lf 1007711) (lf 8560081958509419560968) (lf 1007711) (lf 1007711)) (lf 3391773)) (node (node (lf 15100780689) (lf 123155772080156) (lf 15100780689) (lf 15100780689)) (node (lf 4094009373) (lf 1130485979237498892) (lf 4094009373) (lf 4094009373)) (node (lf 7047258181) (lf 1062977062656868366) (lf 7047258181) (lf 7047258181)) (lf 3424597))) (node (node (node (lf 1543577607) (lf 1144003926019784732) (lf 1543577607) (lf 1543577607)) (node (lf 8633859947400709554314) (lf 100067101294636) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1646729) (lf 972867689868099620) (lf 1646729) (lf 1646729)) (node (lf 7584211049) (lf 9076861052532334362712) (lf 7584211049) (lf 7584211049))) (node (node (lf 9961448981879765196810) (lf 14362632278) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 106114751766697) (lf 105565196386356) (lf 106114751766697) (lf 106114751766697)) (node (lf 119311307415701) (lf 1130538760896692312) (lf 119311307415701) (lf 119311307415701)) (lf 8523800687)) (node (node (lf 963870386419851398) (lf 1008885488885170192) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 9076653869361651925142) (lf 139652204838996) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241820701) (lf 1044909887723470856) (lf 6241820701) (lf 6241820701)) (lf 3162407)) (node (node (lf 29140078338053) (lf 7084369466302363254814) (lf 29140078338053) (lf 29140078338053)) (node (lf 4362592303) (lf 137998105427980) (lf 4362592303) (lf 4362592303)) (node (lf 15369543845) (lf 9002983966861419020308) (lf 15369543845) (lf 15369543845)) (lf 3178857))) (node (node (node (lf 92918464454789) (lf 109962438402120) (lf 92918464454789) (lf 92918464454789)) (node (lf 97318390243469) (lf 9371954890327439704108) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 91269867880486) (lf 42336231399437) (lf 42336231399437)) (lf 68727329169461)) (node (node (lf 11879456909) (lf 7379400270195359711248) (lf 11879456909) (lf 11879456909)) (node (lf 16308953267) (lf 109963377180726) (lf 16308953267) (lf 16308953267)) (node (lf 135804250415315) (lf 5534653800828964536328) (lf 135804250415315) (lf 135804250415315)) (lf 3162371)) (node (node (lf 237595) (lf 7084324429206577840156) (lf 237595) (lf 237595)) (node (lf 105565532897448) (lf 137999849668635) (lf 105565532897448) (lf 105565532897448)) (node (lf 6510338079) (lf 6493992581253686394892) (lf 6510338079) (lf 6510338079)) (lf 3244337)) (node (node (lf 1368103) (lf 10604118046) (lf 1368103) (lf 1368103)) (node (lf 12819226783) (lf 138004279394318) (lf 12819226783) (lf 12819226783)) (node (lf 1621357445551800420) (lf 6494001601647080685604) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3211639)))) (node (node (node (node (lf 1204363) (lf 783705503086960656) (lf 1204363) (lf 1204363)) (node (lf 97318121824393) (lf 1008905283852566580) (lf 97318121824393) (lf 97318121824393)) (node (lf 97926681115941660810297348) (lf 1062934734143586324) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 68727060930605) (lf 7231952435987167510576) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 42333143965709) (lf 1135001675037114412) (lf 42333143965709) (lf 42333143965709)) (node (lf 91277957943850287122169870) (lf 105564793733166) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13758963857) (lf 1130538758212337712) (lf 13758963857) (lf 13758963857)) (lf 140204310421719)) (node (node (lf 46732801187861) (lf 7084333429808762830864) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702591025301) (lf 12885819456) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441764553) (lf 8559964864919107715080) (lf 119311441764553) (lf 119311441764553)) (lf 3244303)) (node (node (lf 10551960965571011592206) (lf 900805694897848348) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 2056371) (lf 1062934733338279944) (lf 2056371) (lf 2056371)) (node (lf 1990885) (lf 972859988789870606) (lf 1990885) (lf 1990885)) (lf 3195205))) (node (node (node (lf 10000343173) (lf 774708756574732316) (lf 10000343173) (lf 10000343173)) (node (lf 8560118009301034123428) (lf 7084333445201925619756) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1646665) (lf 1062934734277804054) (lf 1646665) (lf 1646665)) (node (lf 1067481769849749676) (lf 8560262128882793775160) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 6346382602072256233604) (lf 12886237248) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 35737416605713) (lf 116559910174766) (lf 35737416605713) (lf 35737416605713)) (node (lf 64327672045637) (lf 1062957274601717828) (lf 64327672045637) (lf 64327672045637)) (lf 2089211)) (node (node (lf 3691241495) (lf 105562780467216) (lf 3691241495) (lf 3691241495)) (node (lf 93696104730989123407855638) (lf 123158993305676) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056413) (lf 9076590792574226530312) (lf 2056413) (lf 2056413)) (lf 3522845)) (node (node (lf 123155906789520) (lf 1134992876326748188) (lf 123155906789520) (lf 123155906789520)) (node (lf 12953559221) (lf 1130494775330652172) (lf 12953559221) (lf 12953559221)) (node (lf 7852564549) (lf 134148204118030) (lf 7852564549) (lf 7852564549)) (lf 3424599))) (node (node (node (lf 2617434119) (lf 900809546275553310) (lf 2617434119) (lf 2617434119)) (node (lf 26941055082509) (lf 105564659515436) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564270277) (lf 90170356252708) (lf 14564270277) (lf 14564270277)) (node (lf 62129722695729) (lf 1108015258624966764) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 9346855575561) (lf 1335408) (lf 9346855575561) (lf 9346855575561)) (node (lf 7084346957107568115856) (lf 112162266251316) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 134704470204565) (lf 138004279443560) (lf 134704470204565) (lf 134704470204565)) (lf 140204511772862)) (node (node (lf 3825393673) (lf 1143993478645940240) (lf 3825393673) (lf 3825393673)) (node (lf 1515577) (lf 1144031961552912470) (lf 1515577) (lf 1515577)) (node (lf 15101305045) (lf 882782497342078988) (lf 15101305045) (lf 15101305045)) (lf 3309863)) (node (node (lf 88255274414894044026257412) (lf 105563719991326) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228309023) (lf 85222217662478) (lf 4228309023) (lf 4228309023)) (node (lf 7047274535) (lf 7969732112650693017622) (lf 7047274535) (lf 7047274535)) (lf 3342697))) (node (node (node (lf 900799099506311300) (lf 123156577386563) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130303739076749) (lf 138550008840236) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249124496039062568972) (lf 1130538757541249062) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 139104664576213)) (node (node (lf 1450129) (lf 86871082516496) (lf 1450129) (lf 1450129)) (node (lf 29140480991253) (lf 117659958689846) (lf 29140480991253) (lf 29140480991253)) (node (lf 16577650899) (lf 8559919828922833928200) (lf 16577650899) (lf 16577650899)) (lf 3293443)) (node (node (lf 1286299) (lf 9371720694350722990108) (lf 1286299) (lf 1286299)) (node (lf 1007677) (lf 698139315229851656) (lf 1007677) (lf 1007677)) (node (lf 1843297) (lf 8707655913298387664908) (lf 1843297) (lf 1843297)) (lf 3359031)) (node (node (lf 10847144912192639614982) (lf 783720904437121068) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4362543153) (lf 134150821412878) (lf 4362543153) (lf 4362543153)) (node (lf 1621357445551784008) (lf 8560081973902582349860) (lf 1621357445551784008) (lf 1621357445551784008)) (lf 3187075)))) (node (node (node (node (lf 1089541) (lf 900809545336029200) (lf 1089541) (lf 1089541)) (node (lf 128104447402121) (lf 1008918477992099916) (lf 128104447402121) (lf 128104447402121)) (node (lf 1026937276964864197) (lf 1098963531162615828) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 110016382146554406048989228) (lf 9076626843361478115376) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 81000833945388945089052676) (lf 11678277678) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 855780697969082534) (lf 900815590502498350) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 5839167571) (lf 1044936279022436408) (lf 5839167571) (lf 5839167571)) (lf 140204310192311)) (node (node (lf 117108525670533) (lf 8264925050528321617936) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857885867424759972) (lf 918844282663174216) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311374647496) (lf 9002749773083725561864) (lf 119311374647496) (lf 119311374647496)) (lf 3522833)) (node (node (lf 104464276209814) (lf 112160655638556) (lf 104464276209814) (lf 104464276209814)) (node (lf 9224227824150015983770) (lf 1098963530357309448) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1892515) (lf 972874282441244686) (lf 1892515) (lf 1892515)) (lf 3375437))) (node (node (node (lf 11074117765) (lf 918820090991370268) (lf 11074117765) (lf 11074117765)) (node (lf 8560118009301034107016) (lf 783720900679024684) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 57730333745161) (lf 1098963531296833558) (lf 57730333745161) (lf 57730333745161)) (node (lf 69826572574827) (lf 8560262135479863541828) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7527046286980775231620) (lf 13423108168) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11216124835161333678124) (lf 1008901981559586862) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 102762974726248130400632852) (lf 1130537660042870852) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8389566573)) (node (node (lf 47832447049751) (lf 7822338300747308433424) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107859607) (lf 138552156323916) (lf 101717107859607) (lf 101717107859607)) (node (lf 137453719142554) (lf 8707691939896383438856) (lf 137453719142554) (lf 137453719142554)) (lf 3473695)) (node (node (lf 123158188490896) (lf 774711505488019486) (lf 123158188490896) (lf 123158188490896)) (node (lf 12685058221) (lf 828747552983023628) (lf 12685058221) (lf 12685058221)) (node (lf 16443580645) (lf 7969669061156398088212) (lf 16443580645) (lf 16443580645)) (lf 3318163))) (node (node (node (lf 11208417415) (lf 10603749406) (lf 11208417415) (lf 11208417415)) (node (lf 90671650296583557193433100) (lf 112161729380396) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 119310502109321) (lf 1130504672680280102) (lf 119310502109321) (lf 119310502109321)) (lf 7986913395)) (node (node (lf 1224988445433233416) (lf 139646433361987) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 864788446778294416) (lf 1008905280094470196) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 9002984002601856041108) (lf 138004547879020) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8523849793)) (node (node (lf 5972860937) (lf 711654510547943452) (lf 5972860937) (lf 5972860937)) (node (lf 4362543157) (lf 1144037459111051360) (lf 4362543157) (lf 4362543157)) (node (lf 14832804045) (lf 6051198665889813790732) (lf 14832804045) (lf 14832804045)) (lf 3457325)) (node (node (lf 99517145063557) (lf 9298077834343338311710) (lf 99517145063557) (lf 99517145063557)) (node (lf 8523341855) (lf 137999849668622) (lf 8523341855) (lf 8523341855)) (node (lf 16577798375) (lf 8560117995003019984918) (lf 16577798375) (lf 16577798375)) (lf 3309933))) (node (node (node (lf 900812294115631236) (lf 139649252352126) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 8707709976289488486540) (lf 8264952088618760306734) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15906480325) (lf 1130511270421233712) (lf 15906480325) (lf 15906480325)) (lf 139104664330421)) (node (node (lf 10134659219) (lf 954855489643642896) (lf 10134659219) (lf 10134659219)) (node (lf 64324987297813) (lf 9371954895824997842998) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777753) (lf 972852292208410632) (lf 1777753) (lf 1777753)) (lf 3178761)) (node (node (lf 1286173) (lf 783712104586002460) (lf 1286173) (lf 1286173)) (node (lf 94905178124558540946620442) (lf 747682759421771784) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1843417) (lf 7969876222341210996748) (lf 1843417) (lf 1843417)) (lf 3277113)) (node (node (lf 127005875314855) (lf 1008900885806055468) (lf 127005875314855) (lf 127005875314855)) (node (lf 12953575601) (lf 738675560972320788) (lf 12953575601) (lf 12953575601)) (node (lf 1049465172316979368) (lf 7231952429390097743908) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3441021))))) (node (node (node (node (node (lf 1106053) (lf 3408255) (lf 1106053) (lf 1106053)) (node (lf 8486322021408760414342) (lf 918829992770109486) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 565315) (lf 828747553519894548) (lf 565315) (lf 565315)) (node (lf 109412288176133265261412394) (lf 7969786164642314584102) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 11476770955) (lf 810742495423397932) (lf 11476770955) (lf 11476770955)) (node (lf 26941189316623) (lf 8264961095818015064110) (lf 26941189316623) (lf 26941189316623)) (node (lf 1679561) (lf 1062946279485440048) (lf 1679561) (lf 1679561)) (lf 1135041811574325428)) (node (node (lf 1220629) (lf 7527046280379342618640) (lf 1220629) (lf 1220629)) (node (lf 101716973740181) (lf 8265060184905422045248) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510288983) (lf 6789068426640514777096) (lf 6510288983) (lf 6510288983)) (lf 3358987)) (node (node (lf 10537312397) (lf 810733702350274588) (lf 10537312397) (lf 10537312397)) (node (lf 2056381) (lf 1130504670667014152) (lf 2056381) (lf 2056381)) (node (lf 876647) (lf 8707908114877520871436) (lf 876647) (lf 876647)) (lf 3350935))) (node (node (node (lf 1409392645) (lf 10939924496) (lf 1409392645) (lf 1409392645)) (node (lf 128105521160357) (lf 123156577517664) (lf 128105521160357) (lf 128105521160357)) (node (lf 1761481) (lf 1130500273559961622) (lf 1761481) (lf 1761481)) (node (lf 130307900154029) (lf 8560262124484747264048) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 95118293082253) (lf 98966986162228) (lf 95118293082253) (lf 95118293082253)) (node (lf 1450033) (lf 7896125293534955274286) (lf 1450033) (lf 1450033)) (node (lf 1089988771796639890) (lf 138001058218040) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 1144050110474928310)) (node (node (lf 954862087049461892) (lf 7379508356586416799760) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1499191) (lf 138551887888456) (lf 1499191) (lf 1499191)) (node (lf 761931) (lf 6789194527430081380360) (lf 761931) (lf 761931)) (lf 3424537)) (node (node (lf 15100797073) (lf 9298113862040845713436) (lf 15100797073) (lf 15100797073)) (node (lf 4094074925) (lf 698139315498287116) (lf 4094074925) (lf 4094074925)) (node (lf 1876069) (lf 1062968266563715086) (lf 1876069) (lf 1876069)) (lf 3539277))) (node (node (node (lf 7231862348606289805445) (lf 10469531676) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11611234443) (lf 810742498443296812) (lf 11611234443) (lf 11611234443)) (node (lf 13490495625) (lf 1130500274499485732) (lf 13490495625) (lf 13490495625)) (node (lf 62129856946281) (lf 8707908156658962727000) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 25840603750407) (lf 1135019264605519939) (lf 25840603750407) (lf 25840603750407)) (node (lf 97318524526737) (lf 138550143057966) (lf 97318524526737) (lf 97318524526737)) (node (lf 117112149942421) (lf 1130533263338471512) (lf 117112149942421) (lf 117112149942421)) (lf 1139548160517701820)) (node (node (lf 963857191810515078) (lf 9371864802941729341456) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 135802505322663) (lf 9371954912317672259668) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510321693) (lf 8707836055084459556872) (lf 6510321693) (lf 6510321693)) (lf 3260709)) (node (node (lf 1400995) (lf 9297933719155262193694) (lf 1400995) (lf 1400995)) (node (lf 16980091037) (lf 1062934733606715404) (lf 16980091037) (lf 16980091037)) (node (lf 15906676901) (lf 8707655917696434176020) (lf 15906676901) (lf 15906676901)) (lf 3195235))) (node (node (node (lf 4899086345) (lf 94569274826796) (lf 4899086345) (lf 4899086345)) (node (lf 97318390292645) (lf 117659287601196) (lf 97318390292645) (lf 97318390292645)) (node (lf 7181279307) (lf 1130531060959739942) (lf 7181279307) (lf 7181279307)) (lf 2007157)) (node (node (lf 9731940489) (lf 1144052854756982908) (lf 9731940489) (lf 9731940489)) (node (lf 7717969971) (lf 138550545711156) (lf 7717969971) (lf 7717969971)) (node (lf 12617996333166656897046) (lf 134150821412974) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 8389533761)) (node (node (lf 1261056277933637640) (lf 1008898685977493532) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 106115288703145) (lf 1144052852273938544) (lf 106115288703145) (lf 106115288703145)) (node (lf 16980353181) (lf 7231799293808627335180) (lf 16980353181) (lf 16980353181)) (lf 3506479)) (node (node (lf 8412490009117514285188) (lf 1008893185466564638) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819292335) (lf 107762541953038) (lf 12819292335) (lf 12819292335)) (node (lf 1892519) (lf 9076770944255903072278) (lf 1892519) (lf 1892519)) (lf 3195253)))) (node (node (node (node (lf 1138823) (lf 711647910458277904) (lf 1138823) (lf 1138823)) (node (lf 92919941079177) (lf 95668786823214) (lf 92919941079177) (lf 92919941079177)) (node (lf 46734412161093) (lf 1130522263658627092) (lf 46734412161093) (lf 46734412161093)) (node (lf 68726792478797) (lf 8707908129171172032550) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 24740957888523) (lf 1008900885470511148) (lf 24740957888523) (lf 24740957888523)) (node (lf 61026049777679) (lf 7896071250339426730030) (lf 61026049777679) (lf 61026049777679)) (node (lf 1646737) (lf 1098975076504469552) (lf 1646737) (lf 1646737)) (lf 13798732086116386258998)) (node (node (lf 3557007381) (lf 94567664025616) (lf 3557007381) (lf 3557007381)) (node (lf 134702859493557) (lf 117660629778496) (lf 134702859493557) (lf 134702859493557)) (node (lf 5973385289) (lf 6789077433839769534472) (lf 5973385289) (lf 5973385289)) (lf 3244301)) (node (node (lf 8117414155484147122316) (lf 8265006121918684200988) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2056383) (lf 1130522262853320712) (lf 2056383) (lf 2056383)) (node (lf 106994141370981130044981282) (lf 9076861010750892507148) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3473729))) (node (node (node (lf 4630683653) (lf 1143993478645571600) (lf 4630683653) (lf 4630683653)) (node (lf 128104984289417) (lf 16912810108) (lf 128104984289417) (lf 128104984289417)) (node (lf 1761415) (lf 1130511268676403222) (lf 1761415) (lf 1761415)) (node (lf 139104127393965) (lf 9076861030542101807152) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112710479093893) (lf 12215148598) (lf 112710479093893) (lf 112710479093893)) (node (lf 35737416622097) (lf 9298077843139431333934) (lf 35737416622097) (lf 35737416622097)) (node (lf 64327403610181) (lf 1130522266879852612) (lf 64327403610181) (lf 64327403610181)) (lf 1040507)) (node (node (lf 2080563219) (lf 100065222246416) (lf 2080563219) (lf 2080563219)) (node (lf 65424767508503) (lf 116561923440716) (lf 65424767508503) (lf 65424767508503)) (node (lf 680011) (lf 8707655911099364409352) (lf 680011) (lf 680011)) (lf 3440925)) (node (node (lf 15101075613) (lf 9298167905236374257692) (lf 15101075613) (lf 15101075613)) (node (lf 8389107757) (lf 738675560435449868) (lf 8389107757) (lf 8389107757)) (node (lf 7047258149) (lf 127550731649038) (lf 7047258149) (lf 7047258149)) (lf 3473749))) (node (node (node (lf 2617319431) (lf 1144000075715338268) (lf 2617319431) (lf 2617319431)) (node (lf 1417261) (lf 7527136367765052981292) (lf 1417261) (lf 1417261)) (node (lf 15638143177) (lf 1044925283906158628) (lf 15638143177) (lf 15638143177)) (node (lf 62129856913457) (lf 1062977062791118952) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9961448981879765196806) (lf 14362001475) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 97318390276241) (lf 109963242962996) (lf 97318390276241) (lf 97318390276241)) (node (lf 134704738771093) (lf 1062977065811017832) (lf 134704738771093) (lf 134704738771093)) (lf 115457101795695841518534718)) (node (node (lf 1543675913) (lf 123154966773776) (lf 1543675913) (lf 1543675913)) (node (lf 9076626847213796245654) (lf 1008923971792142422) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8389369933) (lf 1062924286232985608) (lf 8389369933) (lf 8389369933)) (lf 3211559)) (node (node (lf 55528894341157) (lf 8264961087021922041886) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592287) (lf 1098963530625744908) (lf 4362592287) (lf 4362592287)) (node (lf 1892455) (lf 8707908119275567382548) (lf 1892455) (lf 1892455)) (lf 3211625))) (node (node (node (lf 110512261111941) (lf 112161461657676) (lf 110512261111941) (lf 110512261111941)) (node (lf 130304007577765) (lf 11543642156) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928551661581) (lf 137999850258470) (lf 59928551661581) (lf 59928551661581)) (lf 13724936101522781798452)) (node (node (lf 11879456905) (lf 85771570872336) (lf 11879456905) (lf 11879456905)) (node (lf 8929043885775664726162) (lf 112162400469046) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16577667287) (lf 6789032397843495747592) (lf 16577667287) (lf 16577667287)) (lf 3187075)) (node (node (lf 253979) (lf 7527046286976412385308) (lf 253979) (lf 253979)) (node (lf 516157) (lf 698134917183275016) (lf 516157) (lf 516157)) (node (lf 8523604055) (lf 9002749775282748817420) (lf 8523604055) (lf 8523604055)) (lf 3375413)) (node (node (lf 10846928735012479320070) (lf 1134993975838375966) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 17114325167) (lf 129752774836238) (lf 17114325167) (lf 17114325167)) (node (lf 13282160193960349040712) (lf 6789194542823244169252) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3252619)))) (node (node (node (node (lf 1335435) (lf 783715955024183312) (lf 1335435) (lf 1335435)) (node (lf 128104984289447) (lf 12080971828) (lf 128104984289447) (lf 128104984289447)) (node (lf 97926681115943859833552900) (lf 1130533258775068692) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 62129722466349) (lf 7969822198936891752496) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 42334217707533) (lf 1008901980485435427) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318524510375) (lf 9371810776238875213870) (lf 97318524510375) (lf 97318524510375)) (node (lf 15101173905) (lf 882806692436803640) (lf 15101173905) (lf 15101173905)) (lf 140204310421687)) (node (node (lf 99516339626131) (lf 7379481334988652527632) (lf 99516339626131) (lf 99516339626131)) (node (lf 103915996881045) (lf 138551351017536) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709622509769) (lf 6493992579054663139336) (lf 123709622509769) (lf 123709622509769)) (lf 3375377)) (node (node (lf 10551960982613777399830) (lf 109961632350236) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1400987) (lf 1130533257969762312) (lf 1400987) (lf 1400987)) (node (lf 1876131) (lf 792723697592205326) (lf 1876131) (lf 1876131)) (lf 3293509))) (node (node (node (lf 11074084997) (lf 783715955829489692) (lf 11074084997) (lf 11074084997)) (node (lf 8560081976655523119240) (lf 7527055302971760164908) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57730333745221) (lf 1130533258909286422) (lf 57730333745221) (lf 57730333745221)) (node (lf 1135037413930401964) (lf 8707836081472738623544) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 7526974222789667537028) (lf 12885450816) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 62126769446957) (lf 8265105211006091182126) (lf 62126769446957) (lf 62126769446957)) (node (lf 64327135043605) (lf 1130533261996294212) (lf 64327135043605) (lf 64327135043605)) (lf 2056435)) (node (node (lf 5838725143) (lf 7527172381168909221904) (lf 5838725143) (lf 5838725143)) (node (lf 93696104703966975552176150) (lf 9371954907919625748556) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1810587) (lf 7231952413996934955016) (lf 1810587) (lf 1810587)) (lf 3359007)) (node (node (lf 123158188507292) (lf 1144000075715706908) (lf 123158188507292) (lf 123158188507292)) (node (lf 12953559213) (lf 792718755963994124) (lf 12953559213) (lf 12953559213)) (node (lf 7852564517) (lf 1108019656671526926) (lf 7852564517) (lf 7852564517)) (lf 3359067))) (node (node (node (lf 10134560903) (lf 89620801781790) (lf 10134560903) (lf 10134560903)) (node (lf 59926672416805) (lf 7822320301741961707564) (lf 59926672416805) (lf 59926672416805)) (node (lf 15638012101) (lf 1098968479434702884) (lf 15638012101) (lf 15638012101)) (node (lf 7584194609) (lf 9076897092324469669996) (lf 7584194609) (lf 7584194609))) (node (node (lf 26939175854093) (lf 917571) (lf 26939175854093) (lf 26939175854093)) (node (lf 797232803100295312) (lf 9298077846437966217268) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 9003002018649834406084) (lf 1130537662458789992) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 17114808510)) (node (node (lf 5972877321) (lf 138548129792016) (lf 5972877321) (lf 5972877321)) (node (lf 35737953558581) (lf 138552827412566) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101305037) (lf 972854491231666188) (lf 15101305037) (lf 15101305037)) (lf 3326247)) (node (node (lf 99517413531813) (lf 109961766567966) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341879) (lf 137998775795726) (lf 8523341879) (lf 8523341879)) (node (lf 7986864231) (lf 6789194535126662774806) (lf 7986864231) (lf 7986864231)) (lf 3506539))) (node (node (node (lf 7379454313395251101828) (lf 11275624560) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 6936768500368374268044) (lf 139649520484396) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12249124504285601153036) (lf 828759098861748272) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 139104664576181)) (node (node (lf 1204243) (lf 774711504548495376) (lf 1204243) (lf 1204243)) (node (lf 31339638464533) (lf 1008906379606097974) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134423) (lf 630578722004631560) (lf 14430134423) (lf 14430134423)) (lf 3350935)) (node (node (lf 1302683) (lf 7379481341585722294300) (lf 1302683) (lf 1302683)) (node (lf 516147) (lf 698140414741495816) (lf 516147) (lf 516147)) (node (lf 1585320401457348696) (lf 9002803818478277361676) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3408183)) (node (node (lf 100617059377319) (lf 810742502201393196) (lf 100617059377319) (lf 100617059377319)) (node (lf 11806208975238779568176) (lf 138005084798990) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 128108474212521) (lf 8707655926492527198244) (lf 128108474212521) (lf 128108474212521)) (lf 3219847)))) (node (node (node (node (lf 872488965) (lf 900799095143686160) (lf 872488965) (lf 872488965)) (node (lf 101716705222821) (lf 112161461239884) (lf 101716705222821) (lf 101716705222821)) (node (lf 954875284611965060) (lf 1130538756333289492) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 110016824881924623630434348) (lf 7969876242132420296752) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 81000834017446539126980612) (lf 11677491246) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 96768768688294) (lf 109962840309806) (lf 96768768688294) (lf 96768768688294)) (node (lf 14430150867) (lf 1130531062167699512) (lf 14430150867) (lf 14430150867)) (lf 1144050111280365782)) (node (node (lf 117110136348821) (lf 783705507516235792) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857885867424759956) (lf 112163608428616) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123159866687688) (lf 6494001586253917896712) (lf 123159866687688) (lf 123159866687688)) (lf 3358995)) (node (node (lf 10671595665) (lf 9298077833243826683932) (lf 10671595665) (lf 10671595665)) (node (lf 1548349) (lf 1130537656016338952) (lf 1548349) (lf 1548349)) (node (lf 1990891) (lf 1098975073886666766) (lf 1990891) (lf 1990891)) (lf 3391821))) (node (node (node (lf 13221601413) (lf 954852741669879836) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 95669054717996) (lf 1400875) (lf 1400875)) (node (lf 1477237857281671176) (lf 1130537656955863062) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 69826572574767) (lf 8707836088069808390212) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7527046286980976582788) (lf 13422362691) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11216124826914795126800) (lf 123156980039726) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 102762974708232082422267924) (lf 1130538759554515012) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 114852565098911132447113276)) (node (node (lf 118208171532435) (lf 8265060158517142978576) (lf 118208171532435) (lf 118208171532435)) (node (lf 135802102669479) (lf 139651667968076) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810525) (lf 9002839845076273135624) (lf 1810525) (lf 1810525)) (lf 3490079)) (node (node (lf 303139) (lf 783718704742776862) (lf 303139) (lf 303139)) (node (lf 12685058205) (lf 882790748511567884) (lf 12685058205) (lf 12685058205)) (node (lf 15638241477) (lf 6493992585651732906004) (lf 15638241477) (lf 15638241477)) (lf 3375457))) (node (node (node (lf 1237127) (lf 1134996726899245086) (lf 1237127) (lf 1237127)) (node (lf 90673421238059478307651620) (lf 9298077842039919706156) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638143177) (lf 882796796832153638) (lf 15638143177) (lf 15638143177)) (lf 16577896691)) (node (node (lf 1225005488064806924) (lf 16912769148) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 1466419) (lf 123157382692916) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 1099008061853302892) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8523751521)) (node (node (lf 5973155861) (lf 86871887822876) (lf 5973155861) (lf 5973155861)) (node (lf 1405158271937331252) (lf 138553498501216) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 16980353237) (lf 6493920523659648335884) (lf 16980353237) (lf 16980353237)) (lf 3506477)) (node (node (lf 125906229469349) (lf 116558836432926) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575607) (lf 96767425511438) (lf 12953575607) (lf 12953575607)) (node (lf 1908967) (lf 9076626829067826954262) (lf 1908967) (lf 1908967)) (lf 3162479))) (node (node (node (lf 1138699) (lf 783720896249823267) (lf 1138699) (lf 1138699)) (node (lf 8707709974640019669132) (lf 810743597954924590) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758931085) (lf 972874286937866288) (lf 13758931085) (lf 13758931085)) (lf 1135041812513980596)) (node (node (lf 12013707411) (lf 11275468816) (lf 12013707411) (lf 12013707411)) (node (lf 93089501971846011145191444) (lf 12214730806) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 53332287348821) (lf 1062924286097997832) (lf 53332287348821) (lf 53332287348821)) (lf 3211529)) (node (node (lf 10478020865789331144716) (lf 95667980976156) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564861) (lf 1130494775062216712) (lf 1564861) (lf 1564861)) (node (lf 843877) (lf 8560172032700990390284) (lf 843877) (lf 843877)) (lf 3359035)) (node (node (lf 127004935774343) (lf 94569275195436) (lf 127004935774343) (lf 127004935774343)) (node (lf 12953559225) (lf 747682760227078164) (lf 12953559225) (lf 12953559225)) (node (lf 128108541313192) (lf 7969822192339821985828) (lf 128108541313192) (lf 128108541313192)) (lf 3506557))))))
set_option maxRecDepth 524288 in
private def p22789 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbbe0e482ee833b05dc0ce46c98d661b2276bc5e31e613afe02e8ebe8cf30fac33c40bf8d6a02fa74ac0611d2939e62b18e788fd711fc2104589886e3d220fac5d503823b5c0fa42818fea1fac2c4427b84f60e0c14047bb8a620df47a687ba9cef10dc73b4f51805e39da7a7c1870242005405a4ef388a213bc7794f138b8a3c4a737c3e71cdd1cce399837d1e9b1f0c3c147578f0e1d5a209c02b012e104a7a5c0ef00f53b660e082890c9e3b627a4c02f1d963a1c73b4f479dbe3b5e76b85f0867f071419f4efb8c9a17b23d5c7fb0f5539de20385ad1df5134e73b83f6894f3b3c29e8103094d131e26984c69e8b070414781f2882b101c20a4f438c9a17ba7a0c1c103e93c860e085d51e413cfe06a8068800300040344687838a1a1a780c1c11e011a1e19e86869e7b17547864f3b8b5a174432785ee9e73036c034433f8bca0cfa79bc6bd16c53b9677287049e6b19542f74f338eae163c3c387ca9ddb017c77644c3898614f2798c05f09f210ca797c3f303651f663fb87d89e5b00e403c47118fea1c4278fc2590b6211bc78f4f2b806a01e23f1c6450eae1e1c3f14f0f8b7e3c3a794c03900e93c3e2668f0e8eff20143bf837c9d6f177c75b4a5f8d7a297a786c1c11e193c9e01a80748a67071434344e18fde032a26ec4dd0a6613823b4c3b704ed1d363b4874c9e4b00cc07280749e470cbc3484f21865607d2789c03f1e253b7e0e08ede8b131b342c44f1f8c0a187278ec31502493c6e0c381b29ddb177c2278eec9e33167400d4f138906108275bc5bf1e2513d627a853c8bbb17742278eb69e2f061c01d80b6868f0d141a3839c8f8f1fdc3e3858e840f071410342698fea1faa074c03b01d2061c043826901693c560e0804f1dbf176c76f4f13888a17e219fc33f040d1a4e203802508291a3e39687388b131a4c2c4868e9e23009477f4f0f80863c3a75fc5e11d7d3c3e22d84229e1b0a1c0f94f0b830e00ec36a4f09845601ea3eac7d50ead3c1e266812284e309c4134839c9e0b001c00884cf062a049a781c5a90be13c0614481f29dff101c2da84af08293bf624f84fa9df712c420a445d8b92132c22e432586620c923eac7870faa17b277cc40303653bde01d8015010e0c1c1ce47038f7a1c0a77ac05700f13bce2f1835180b610ca1a7c34f07120d42778c5bd0bf93b360df8ecc864b07041924eef83820cb40fa8ed70be51fbe3a887158fde1c52776c4f108653a46005800702891fb60038146864b175402a81f486430c941c083208d0f018474846818b1e1a343e387f70fd905361f78e968293053400881488c7703f409046378d0e165434045938c76164c31b475d8fca1d72775c24105293ba62e681ea898f131c29e4ee781fa051a772c7870fa907460df802904b60742771c0fd024d1a9e32f86828d471a8c2cd86a688f30f8423c47798fe61de2770c17b02ea02da3f3c7f70fcd0c1e1838120848f071c123801a9dbf0cb40fa47e98e8e1f843f44edd870a0e5c13b4edb8f8a1bf23a1c0690e861fdc37f476d8fde1db276cc5ef03e63b5e3e287cc8ed31fd43b447fd8ffa1eb63f987ac88bb117401c84228ccb169435b86650a793b5620384129da706fc0e84ed180ae01d2767c6b70cc214f2766c2f70b5e00b40e94ecb8b5a10dc2f846d78cfa1b1236ac0fd024502fe1f886d6817702ec00480be8cf31ad434e86d48ceb05bc1ea8135032d149e33c86750b4911e612282c5054111d623a852708f13b2635a83e50dad06562b8816f026e0654763c4e90df21cea762cb5b0d8f1b645b0412b8ac61b1a092c125001604aa03ec1c3006e172c189822503d101ee03e800700f51bce021841e8de3001437986f08e4f1fcc3934eb38afa13c47594ec387de1b4a760c5bf08393afe0e2833d0436081a75ec64f0ba217ca75dc5af03a13ae61f586d29d6f13bc21944d1898a134429e4eb58ba219342f94eb38892147a758c6cd0c9a2d92757c90f133a025c4b94ead81fa052a3bec7e10ef93aae0e1804500353aa624f853c9d4f3a8c2f847df8fea1f7a752c4f70a792fce5f98bf10a793a8e74f87ce9d43173402284208f2f1ef43cb4e9f8fee1d0a74cc4f1089210ca3a5c0ff07391bde37b874a811305ec044429785320a5c1ce4a718dbe1b6c53847379d321cda104c1c504113a7608081449d3703f40a24e99900a1efa74bc6b50dad3a560e285e704111c3e3f7870e8fb71fbc3ed4e938d661b1a3cac7f70f293a462f382068f6720143d947b58e5a1f023adc7fb0eb51be637c87b49d1f0b242024e8d8f2e1ef43a44e8b876e39ea744c7730fe61cba369c6b50da53a1e3ca87f70f9d3a163b987f30ff93a0e122829c8c0317742fc45ff8bfe16443004e818df61ffa73fc35307220a9273ec1c703920e7273dc24504f939e635983c50c5e1b2273bc78b0e5b1fec3964e7583ae0ef413b47718ff61dc240ec81d003539ce17083029ce318541314e6f85d209141de839c9cdb08b416d4e6b8b92108a734c7410f8b1fd43a646ef8dde1f142c747658fca1d923b0c8050ec1399e24f84da8ff31fec3fc4e658f12398e40287368e7f1f0c39f4803900a200a730c58f0f9a1fd43e246fb8df61cca72fc16d0126061406f8e5d8e5a1fec38c490f9cba297404a890e9cbb024c04c89429cb705b42a383a50305396630583970a79) (ReplayFast.packedGroup 6 0x8c410c8e031ca6384c2d7835f01e61d0203cc0791c260b542ec8e5485ab0b5417d435f8052095476942d581de169c16a8e030b6e16e43a342d585aa394c03e8e2f00f2384c0778037045211940f48deb05e20cac3e189090ea50bee16a8e5300fa38bc03c8e131dea37ac19587c30e9e1d4c74f877d05f6380c01b82290b8207a4178835e85f70b5472980ef099e391422e8f0f1cae374417d8e8c899f01f471780ef00623a9c0e98ed31ba20bc417c82551cae363c2678f529deb0b547298eed01dd3a9e01782f703a51196232803704523bd2746c02d03a51f0e02a832b1e810b5603e8e2f00f2384c2ea82d50f8617b43e680f38f8a03ca3e1c0ef0b5a16ac3a3ce4508ba395a079ced91b6501e6077846100f2083c70180f305ee374402c8ea281e703cc729874700b217ae078807480f317ac02c8f2b1ba201e417d82f71cae380c01b85cb03d101e602c80f31ca601e43a3c039006e39147468e0281e70164077807d1c5e33946718465043a03cc2f08f2b0f86380c77882071ba239142dc80311cae0c9c17e81d30e8e24263be835f87ea0d7a2f5c0ef0bd624247298465043a1784778490981de17ac22e8e4505e2016474689091c053a362d6807d1c5e00c40e98e9f05aa1f3c2f685d11ca917ae02c83551d1a0c842f58ea381e23c9a746c059121300dc10780790bd7118407745858b22079a079c229006e016407943f99d3e17aa077c0f101dd0db63cc86f703a50c16258841481df03bc02b8e4d00fa38bc182801d007200dc01a80331c8a380c6e88d8f04f612c412a836d07f2394c3fa84f704aa16e46728ce31da61d246d9879701ae105c29e890908d6155424d43f9886e08521b6c43504290c16077844d1da10b563278e5484d7061c0da42679c8a16fc3f5422b806601d210ac5b91da63a3420a40f38bc21704103820503d239bc0f340ef889a37ac726805b00ea00d40a98dd080fb01f4709821501e6113403d407d81de01f472984631e1101f62ea822b1ee239347948db300a63db46e882d51c0600dc03e8e3b0b1239142e681e704da363c04080271eb637ac07c858480fb36cc7b68dd11e523dc411582d51c0600dc2ea8e4d00a63394671807d1cae16ac2c481f51c8a0c9c2e681e703d209ac1338305073a0fe41b642d58baa014c01685af1d463b343cf8e3b049e17c43e687c503e60a0c20182d49d471754753422b9e523db46e8822f045608847298e3b1c0617547668ea31ed13dc623080ef1e1301ec7848e3b1e523db46e8822f0442394c70185d51d9a16bc7534f299b66014c7b68dd1086a03cc7848e3b1e5239140178f711c0616e417b81d30e821f1403d822f1ca617547ba4f71886a03cc7b84f29886a03cc7948e031ee3088403d4f299eda374421a80f31ee63c2471d845d1cae0bec6d98053005a16dc0e987410f8a3ca47b88e529e533ca479080571bd53dce07984351b66014c7b68dd11c9a3dcc72985d5086e391402d803900ee08ac1108e3b1c063b343a087c51eeb07cc1478e549ee703cc21a8f71845e01ea7b7c32b03e93db601a80ef1ed7016c22680749ed3088470185af0be113263bb8334898713242614f6789523d9617881249ec706440db40878c12021a743c3df0809033e2c08644819b3a1c2f94003819e000c06645eb8f9e17aa322c28b0c89135626a8424810f021c1264f618baa3d1a7afc3eb07393d762ba81b49eb7015c0394f598ab21b027abc0551e413d5618a84d69ea7061c0924f518b5617c22dac5b508293d3e26684229e9b16b43eb4f498b7e10827a3c2870fdd3cf62588eee9e6b087402c80769e6315fc76a45f5843a17ea2f9c5f50afe17ca2c2c1c106563c840fa874f0b0a1bc2735c4d51cd53cb602d87f49cff0f9c73f4f1f9e821bd43aa4ef7800a1e4a777ce710b5a00bc3e7879508293b660298f3c9d7717540f94e718b5a17ba72fc5ab0be939662e28420900b057c6df47fb851e1fbe06587ef03e51fde2f384328feb177c21947f382f63bda3f8c5d51ddd1f961d68e5e8fc300ec7a747d78baa3b623e5c5a91e69104e20384128f9317547a347c388b63cb23dec6b91cb11ee61d78e708f6f012c79e47a58c963c7a3d1c04f1e190c1e07f83068f3f06fc75d46d78d661b5a0c1c16d0305064e0b78192833305bc0cc46bf8d5a1afa0eac1bf03a9074e0df81d2830b05b40c2417f82da05fa0c0c16d0301105e2038416832f05bc0cb41ef838207ba0f9c1c103e507c60e081f08d9f1abc3674791886e3d4239ac7910e691c763c8871c8ddb1f0c37647878f861e92394c7c30e511c163c387048deb1ef437a479b8fca1e8a38dc7e50e351e163f9879a8ee71fcc3b947098ff61c22383c7fb0e0d1e0e3fd879e8e3f201438f40fb900a03ea042c80501091dd6402877487671f841d947818fc21fc2386c7f70e1900163fa80048c0f1f5c303458f8f96163a390c7c90b1d14c63dc85308e3f1edc29843b38f0a0eca1bec78306f91c263c0837c81f71c7c07d47078e4203ea042c70701091bb63848084800b1bb400246f58dea0012774c1c31dd107462d981d082571acc0954e9980be3a62082c179020909360e3824c8da31ad43684205838a08120c7c175031d07ae0e181ea83d3070c0f441e5838607920f3c1c303cd182e35c860a8d8b1acc36246c38d661b0a360c6b30d81)) (q (ReplayFast.packedGroup 6 0x3e4e0bc817b0386006a222c447088a08da7c8ce9f0f9e17b27c7c17902f6220400d4f8d84ae2eba7c5c17b02f23aac5df803700822dbc5d3843b1dde12dc5e785cb02b62ef41068f888daf157c1e086d69f130c4c0f24f87813206127c2c5c50b86135a7c1c5471c893e0609f814300350a8e18c82a29eff19dc33d85a49efb151c7bd42658b92117421180af815e063a130c26506e609827bdc3ad012606123fec54b0cda1afc3fe8f769ef30f1c3624f77893a140c25e4f298ace3ca27bac3a305523dd2151c5cb03d50a7e151838b053d3dd612082629ee718347494f718ab23a4a082c4a302093db61dd8e929ed33b5c3fb834a9ecf171c0f34f5b8d8a3a4c7a7c5c30bfb17f431a4e9b867a017474d4f3f852a1d9e39f87669e5b090415682629e5718642a786be9e530f1c749430186f60944180434f83da1a241a74f0f87d63a5a784c245058e0fbc1504f01859e075c1194ef58ab21b12746c7790e751ec639a87b09d0b09dc2e381e89caf075c18e4e55850e0cca729cecf0d0539363458b529c8b043c0c14e3b9d0a0c0a717c38b04f1384e2958476936b18644da4e0388e61e6c39847258e5a1c926f5c0431cb125764e1809912b937460fb829a9b67025c06182ab0332363e06f8d538e361cf2672c5b906bd114e2298f2c831b00ec0948175031a14f23f9c02301b61d0c06745b5896e16d23f5c5cd08aa0cea2fec59f0d05161620a8f6703a514663bf875904c513ae77285f0860b008421c8304860f17341834465845a1192270c66305dd131632c85f287f301042e5831903d1066e01f841e81df110c7a740cf8b5e0d7a03fc5cd008a109203cc07f1ca639540cd80ef1c0616bc2e88f430336033c6c780791aa61f4c38183091b650c5e2d785d10c9e0fe41af4309803e012c79f40ef9caa01fc729864d062e393407787030fa60c2218bc31701dd0b76106868681df01e46a982dd01dd11ee27884430fed03be0cd80791aa6033c6c7801f01de01a218bc47b1c8a110418b447b8e061f4c72a807f1ca61744765431780fe394c72a87030fa6066c2e885cd1d42011423d84230be201fc7298ce519c616ac72b84c50a790c260cd8e5500fe394c2e885ef1ce2169c2d58e451cae11542658307808a108a0cdc19b060e37aa0cdc0cf1b1e01fc72980791aa610f4726819b1caa3a642f38e131b66013c147808109c23b6a183c43500fe394c03c8d53087a393421d8e4519ca338c0a78dd1099a15f4379851908f60b56275853c833701e46a980ef81aa36ca067c07f1ca601e46a980cf086a10f421d8e4d1c8a00fc23f8e6b083e16442668e9901dd03a62358ed4819f01fc72980cf1c0616bc72a85d1060e03a438187d31e8503a674680791aa601a40748e2f01b236ca074c0d300fe394c0678e030b5e3a3472a85d100f2354c0cd8deb01d239ac722826d1ba2057472684490afa13c428c84a90c9a3bba136c03b030e3c2c31d84a905e20db420a419b80f2354c0a7815702aa37447268e3b030e15f420181bc81d316442cb80791aa6339402f8e991c9a05740b08dd11c7600ec0c380fd0806048400d81b3061a066c3f940cf9d1a01e46a9803d01d237446d9804b019e0574034814f02b6393406c8deb1c7638bc10f8e9904da1612067cdb31caa01fc72985d10dfa1c0c3f587df0fa638bc32780cf0bdd03a66d9803d1d1a01e46a9804b05aa38bc3f585fd01d10b5603c8d530096395403f8e530ba2193c14580d900d21c04381876d0fa60afc73885ef049e39142d58ee90632395a074cce519c609b40c380e90fc20c5c18482d5073a37ac1fe819b03651fae03c8d53009600f403f8e531caa1bf438187c50fa61fac7098edb851e3aea746c0791aa6008c0128e031c8a1734735c4410675242618881208fd7395403f8e530ba209b410581e70b4e17c2385c4a90afa1482298c5bf08ae0cea22ec0431cd50cee01f87ea85f711dc138c79b0a61099e2ec8f0080ff09c47178e5500f2354c6d9804b0516036417d8e3b04ce1f1438887fb1c26178410d80cb00fe02046c780610a66081419d82a1048a11740c3803b098703ac05a426785f638ec74680791aa609c471780d900961bf4385874100d2099c6c780810986117622e8dd08987099c6c7843500f2354c6728ce31212391421c8e4d0afa130c29049099d1a16fc02189090842380c2358255013d099e21a8e8d08ba374401d89091c06099c22e8dd10b72074c76982f1049e03ac3f04e8d80f2354c00e80230042380c6e88909844e170418881e88ff717643d1477d85f2242217dc07905f6354a138ce5500f2354c18382711b1e1df410b8e130bb236cc04080d50ff539b62dc8ed4899f176400f80d5099d24262db81d28efb112c2ff474785d20d322fec0d300d10c1e03c8d5305bb012c6d942718bfa03b403c8d5319ca338c3a38e3b08ca39340ae8dd1080600ec0c38e6d05ba06cc18383ed04e11d1e03c8d5319ca338c0aa816102b637ac7268dd109863c2a2fec0791aa608b471d82fb82aa058417d44cf851e01a476d81f281df03bc6f5446588be17fa227c5df089e17f222ec0791aa6053c0ae82fb9bd63bb472642d580f2354c0aa814f1c760c446e840f38bce0812077c14f1ba101e6077807900b61144792407981de11846c7807900fb03c403d407980f238ec03e8e2f044a) (q (ReplayFast.packedGroup 6 0x8dc436886508be20ca2fec5c508aa17d623e8420899b13342658c0305fa323a22dc1611701027e04f845b092b01940e8c44b03a1117e04c809310de1254408445b82f205ec78c40c5984a3a6c62c409f813e31ec0628c7f08b62e0421c801d00ca16ec5db8397070a117c0208277188a16e42fa86ff0f2a3a7c7888ed5082a074c647846b09520bc42fe45f586122f7a22fc0c518fe116c5c0815d1805116e0628c7f013e31ec03285bb176e0e5c1c285370a7600dc01a827718061364258846308b617842fa445b99160e5c0ba838d18b20a745ef828f141228e44bd806d0126246a062c5df018908564de8b80818b01942dd845f0bf1027e0328397070a011413b80c50bbe027a0e8c5bb0bf1027e22d83850a6e11f443386c50b2501967c78065190e2edc04f8c7b018a01140218c03007208545c081d103ab3a640ea41d1990631140e88e9f0f9e16cc2e78c8b0b63191c2f642158086300c01c8b811dda07560a78c24818b010c601803903aa2e0204fc065176e321c7c7809f04b6311401b80411702300c06281d582ba31fa062c041180600dc5c0817902ee053c5258c24813f14dc206848500ca2edc643846f1f1e0e141cb827d013e00dc0208b81180603140ad8c76818b031460183130f7a290a062cc03081a14dc29d8c8f09be1d3204fc537081a12140328bb7190e11bc2d88f8f003a0e141cb827d188a027c02381d5018a0c543648a5f191d07565c08c4508de16c41cb838d072607444fc8749047a08cc3cb85e11daa10e463f8e990bba0a841a68208818b11bc2d88175024a12a420b87990dee074204fcc4502ea25bc00e80351806043c0ba81d50e921e5c4ff841680cb03147c78065172a00dc6288385072e09f46528cb5178e33943a2870f003a3e3401a8c1519b608541c685370a760a845f789bd0516027c26c840f1471085610a84b11f2726f46624065818a3e3c6528cb5178e019462880411f26333c21d8bef06121c0c3e98f3b19b53e4e7c98c149f2b056c6504f9382ba3e2e0a78cc51dda30d2032cce50e921c0c3a0871100ca0c245f7406581b6019466d8bef1e5f020414580ca994b00e40218b95182a0574662814f186a2f460bc8177149713c40a34a3782ba33124ffc11112dd027e04080d7013d26f60ba817701e2221e2be81b490cf16f42fc47dd88de10ec76a47bd82ea043c4b7474d896e296a32dce9f0ed5192e325804500722dea325cb89006e312a062c397071a0a840624643985a325c17bc33d1d210b060bc817702b6053c6248c21018f0cf40a240c59f1e0e141cb827d0fba3e34062864b018e0bdc1608b7b01b6190c3a68c428c871f7406382c105ee2dec1c2839704fa3e3c062864b1f1a27fc2f382090c86086c624816102aa31347768c208c8700745bd80db047a313c19e8c21009a190c034843b029e312c0218bfc8c87192c380876d02122f62160c2f7018e0e141cb827d1f1e1f74062864b1f1a07443a2876d02122dc417b8385072e09f47c787dd018a18147c6864b0b6607443a287db0eda186c06d82c101b63e341c2839704fa243424886e914d10bde0638385072e09f47c787dd018a192c7c685370a761ef400e8baf16de16cc76987410f8a219c17b8bb3009e099a17bc6050c962ebc2d9801d1da63a7c3e78741037e00341c28393137a2f0c2f0821b04122ef417b8bbf080e190c377865b0b4a16f45e7831d05f2291a321c5d717a217740b08bc085ef2ef45d781bf001a0e141c980430b7e2e9c18d85a505ee196c4438a330dde175c3218bd10d2e292a4dec5d10bde10ec21e8bbf1782010c23d8ba7029e2eaa433c385072e09f44ff40c7870a0e5c13e8f8f0fba03147c680c7175e16cc325801d02ea05dc76987450eda2e9414582bf057a1e960698f2e818f14dc7c78039090a0e141cb827d0fba03143258f8d018e07443a287db0eda1e945f381098516035c15f40c78072312c2378a3705162f62062cf8d18aa03140df8bcb003a05d429b817703a2219c4fa8961137a1d240638c19008612147ca8cb8818f2f2c5f88081018e042437a40c58b662f2c0e887450e921c3c3cb80c50072010c5cc8c190fc705e40ba817702b605740a78ca5199230e42be814506ca06da062cbcb003a05d429b8177090a32e42378a3712de270420b80c5173200d40888c18818b14dc29d80db013e03145f947dd9f1e0e141cb827d02f205d429b817b1d56010424287dd19722f2c60c846f04b225bc4fc81dd021e290a3eec53702f605e475584851f1e00dc1c2839704fa181432587dd1f262dbc3f18bb3040a173c2f08f8b17853e5623789f89f27096432589fe8fbb192c020803702f605e4755801d03ba3e4c12c87dd1712302c06d8f9518be1d3614485d9009e0afc3a681f29f2b05ec0bc8eab041a056c64b47dd84b205d423785b10f4a28dc4b78a430fba0a243cb8ed5082e04545ff8b75042210ec6084f938c96181401b8b6f0fc62ecc1088bc30ba23e2a3f1c2890bb2013c3f181f29f1f3e4c7c74f8d9f3a3e345e34f8f9f320e141cb827d02f20e340bd801b038a0a747cd8f8f1f3a3e545e34f9d84aa09646284f9b9f360a2c1438c6c9f3714dc29d8bdb05122fca7ccc385072e09f40bc838d02f6321c5db8c8b188a096c00d81c5053a31647c78f97851e2f7a7cacbb3174a2ebc14382571f1d) (ReplayFast.packedGroup 6 0x117e2ec8f4688b705e40ba80411211115617b8c30868311541a044138bbe125215fc17502ee12240da4215842a0a8c48182ad12650a8e15482b112190856480891f056e2452104c5bb0c6a16642fc41d5970a0e141c684050ca20fd454941099cd207ca062c023003e2eba04fc0410545026e04f8435011e01941cb8385018a09dc0ea843d0876026c5e08bbf08fa37ac104409b870a0e4c04d8c55199232e412a85c508fa37ac20e8c190996339c19187e305fa27da04dc64f042a026c626810917d108563278c4b02122f9a04dc64f070a0e4c2e285fd08fa010c20e84cb0646026c5fe8bd302130954067865b0211026e3278397071a0a840ba809b04aa2f64145897d0132043c53d409b8c9e036c00f82150e1a3a7c0678bd90102012c145809b10fe220c519810b0de1085606d876b029e042415f8bd508f63e6a0eac0c5011e2dbc5cc8b7b0c9e17442d78f91019d031604f808f072e0e340628b6f1732193c5b882a101ae0a2c0bd81790386006c0ba8a0f123e25f40ec8a3d0132122c55540c781322402062c17b02f23aac0e1808f087632e4327801b0082302c65c839702ea0e341508be70516283c4be81dd021e29fa04fc0c5011e027c06381d502f605e475581c30036010406d8397071a0a8410a86fd0e061f143e984130892117c5f887b718da179c74c845a88bf193c79d8a9d05162f9a22dcc19029e30e2209ccc91e7632b218bc04b009a2fa474c8bd4842b007c184806917d201345e88bd483ab2f045e5817b02f23aac5df80250b5a023c32781d4818f023c063864f1796023c063864f018a023c29b853b18aa1fcc0258bf2818f023c062809f062e031c10a8c4c818f0e141cb827702ea1124063899514b202642458b1c8683132c20e431797822ebc2d7802303ab2f2c06385d101a617bc77281d485bb302c0a78bd11859085618b8cc883ab01a402681d484132e9c0a781d597a22eaa063c449011e0e5c1c2838d07260a8406388fb122e3e6c2f382090fee3a64277834d041a0d9413b893105522412063c0d901b62e92062cb99011e193c04f8b8d08922e641cb838d16e20a841458a9c813f023c0bc817b013e03145b78b891d562dec18b8b98818b023c0628bbf098a036c00f87cf0fa63a7c38180cf00d2312c0b08157009e325c61682dd18bd0316047817902ea05ec75580c5175e16bc01180c70f9e3a7c0e982f102ae05745d58ba7008618ea063cebd1795031606280db02f605e475580c70e061f4c75e8c54818f007c0bc817700d205840ab804f189230840638c42818b033c18b87490e06085204fc08f013e1c0c3e984c4813f031404f81d50f2a1f3c79d821597960c245f841d5804a16b42068791082a3bfc25481d5177a0c245f141d58682036c03481d5009e05d46388f1d17fd07560ab817902f607140ea820d042a011c00d421582ea05dc10a434182ea2e9c78e8bce83ab05d40bb815703aa085674d8125062a30f20eac68717f1031604f8b6f170a03142e88b98818b00ac2d6817902ea17c42c487cf16ea1e5474f84151dfe33942548b9d16f60c540208128813f16b40bc8175013e17c42c487cf0f2a3a7c0b08b6f16ea00ac67284151dfe2dec2548b9d00820c64094409f8ba205845cc408f818a023c63b845b011e0e140ba838d02ee03c420281b2811f031404f8c8300ca05e40bb808f028a0c9c19e834118b2324c10a845f0f7a07d4382804f0f9e2e043ca81d4842b05e40bd874d0036070c62285af03ea014c5ef408f818a05e40bd8c25042a104c047801b038a3162209c4fd0826202e0bc81750a6e14ec0918f550241023e612809f1906175403280c5042a1d345db839702f20e140bd8eab003609dc6228029011e055c2238b80811f01540e0817502ee202c41d888b10aa023c09781351e3d1d3621a843718f613362e285f4842b0854062445f887a10dc5c0803918f508566128215006a104e0a98c02842b30940ab8b8083ab00e401a8c7b0f22300a062c09f190608540628c7f00ca0e5c1c28537082610d44de8b81087631ec022804308fa09dc601841d099607542cc86c50c71104e63f89bd013e320c10a87bd018a007463f8b8108261d3422f84cd18ed1d363a680688f7b16b42d78c7b008a3112266c6ff1d3e1e5400e8811192613344338c7b0f7a010460185b5191e197c18986828f7b00740ba8c450f7a011a433c01d008a010c6228c0303a60bc417e86a7191d133674f8795003a12a420a8c7b008a311426681d290231c0c3e987058ba617c222fc7030fa61bfc74f845f18f616b42f885d11915117e0228043188a3b346014413809e013462c8c250bce3a62062c215003a31fc04f8c83176e01941cb838502ee169c2c885c50b8e170c63d8277188a323c22f8b81008e10ec20984a9082a1e6438286f70efa31dc3a68069009e0134062474d82ea05dc06988868827320c5c0843b188a05d43a684130e921ef67b281d2882705d438187971daa104c034804d1d323092209c413012a25823a6cb81188a05d40bb823d046e3a6c0928c2505e20d9c02681d30e921c0c03480d30365117e6478c4518f60e140ba8537072614ec01a8c0309be0c8c25b82fd14262614522806d012624a210acc7f02f205ec00d80650bfa31ec04f8c83176e0e5c1c281c304ee117c21d821488bf070c0e28175137a)))) (q (q (ReplayFast.packedGroup 6 0x1dc0248397071a017c5f7829b186a0a1c06c8069122e1bf407580c901022f1a094c0770252016c5ca4129825233140f181611941078e0bb80f502ea3be2094c17701ea05d4443410d85e204a2084c07701da2e5421d80250872333c662805f186a042462885b9021a11943b5410d80ee001c3a18c6918a2017c61a8bef00920e5c1c28c8704f20364143810d178e02041af80c90e81043603b8007042d042603b805f186a17040aa8ca1044e113a076c05b00ef01dc667810d196a03b421d84371f262e52076c109178e01dc66780ed021a32d41828bef010216b401584070a6e12141cb838502ea106c5ca80d5098a23b440d827f0082078c60a8927022a042c20a804b1ded106e182810d196a14dc0848485178e0e5c1c281750a7626f401a8037198a136460a827f0962264c58d809914ad0c160868cb501da04245e38077199e0e5c0bc838502f62fbc20d843b172a006c23d827f0609106e0768109178e05e40bd881d01aa01d45ca430597de0714634839702ea0e3466d82a5051e205c41b8093110104361828b9501da043403a430597de05ec0bc810d0036071463480ed02122f1c1cb838d01aa336c152828f102d04360848bc702f605e47558c5101da01dc66781750072010c5ca8c15060a106c5f7810d087a1164662409d813a1c3c380410d809603540408029037e0c2440f88ed12721bfc08686f0860b00e45ca839702120e140bd81791d5609fc0768bc700ee333c0ba8bef01aa131421e8cc50dee03b6076810981d601dc6678305196a16b466d8109003a00cc01d8b95182a10ec2ee8ed51cee11ac66286f78afa126a2eec5d1060a32d42d687950a631f3c7a1410980ee333c66d85d1060a32d42d6817902ea05ec05a87430036093c63481c317de3144029828f00620422261c0311cda1e6437b8ed2860b00fc23f8ee083df0e5c1c2817502f602dc05d803d04f103b607a806480ef07bc0768b950fde01da076c1ef01da0c14634839702f20e141c6839302f6177c5f78cdb054a0a3c434801b007a00ec7788c51182a337c19182fd14010c1607681ef0a6232d41c28537072614ec2f08743007a00ec2fd8c51182a16f466f832309be0bf425b8a1281db07bc2618c1501da31a410d8f9481db07bc07684c3182a17746288c87009e0c143c987c504ce336a182c531196a16e41828f8a8bbb089c7ca44c381da0e5c0bc838502ea00ec10b827903ae048210bc17502f6130a076c531196a00940ba817701da085c111822d18d23144650804f10ce1d043a487c50f2e3b7c67185dd059a056c60a803b1dc212240dc45dd8a6232d42dc817502f602d401d8c15060a177466248678b7205d40bd8ed31d4e093c60a803b016907be5e3806517de336c0408867172a035402585ff042e07bc634486780ca1fbc7a5407781ce00cc03b47ef872e0e140ba817b045208bc023827901ce00cc05a474382f205ec0e280610035162e2dc80310e863b4a084c1091da511ee0bc817b08f507be14785d90fdd03260e087110f8a07cc0f780c90b1604ec00248558ae6066241dc5a90bdd204621d843d195903ce03080f290171d743c747fd921e23ba3f1c17502ee06e23dec17902ea3c1a3c8c17502ee06ca3b5c155194110a62148b708e1b0cac50144299702011c0308b7d050e0e341cb829b16de0e14214827d172a096451f4429808e10a4386874d8b76177c2fc470d808e2e040308b7d16de020403680491ec22e42230c46d0e3d023e0ba8177036901b6036806f011e035c06c8b6e811f023c5d2445982ea05dc44342bf82f205d401080c512122e9a047c06f00da036c5b8406f80b6011a036c047176e2f7c06a805b1701011e023806d08c20194067808f00e201bc1cb838502ea0e3429b853b02ee06cc0da8493080a0894405836704ee136438640f1806e17aa036c04700da03c415f406d80ca0e141cb804708b200dc13b80cf011e01b401a8175071a14dc29d8177137a06cc26c840506ce1c367ad85928beb014c7a344598bd6011a067c5c5007211642fa408f870a0e5c023874d006e09dc386808f0ed600d400e8175137a03c43c88ba71816303412a80cf086e23dc4b08749012a1e5c73647918a7614dc01a84d90b5e00dc00e81750f7a125412a8bc10f2212c43cc89650dee043c0e947bd82ea27ec08889608ed700d401b806302ea14dc29d864b175e2ff44de80f1189a136425889fb12ca024c47e474d808e01cc07880468e1b1c345e18047011e1d341cb838d054203ca3a6ccd3072e0e34632829d05122fac06b80f111f11c3602380650b76118c2ef85fa8d0f2f0c12a8c4e892b12545df465b82261ff22c2cc43050e2f62262c93711da0264482449584aa312a23dc1c3006e006a22fc6ff08271e5474f8584813730340b08c06808f026c04784131786334c5c8804708f6319402782670ea21c5422f447b99a605e40bd81c50036010c0208cb1189e33943a0871108bf2fac06d804b1e5d011e04d84131722023c5e180db19a60e5c0bc838502ea0e340bd817705422fac14580471d5609dc627825513ea240411b823d1d2a0d9424881b6808f023c04d841317222f0c5f58cd3182205e40bd847b08be31940e2801b008e08340ad8c9c88bf020402580db08bd11ee047809b08262e441cb838d05422f0c5f5808119a6012c06d80f318ca) (q (ReplayFast.packedGroup 6 0x3a43ca802b0c6a180c2c986bb0fce3a7c2e88b6b073605e40b58175071a14ec0bb8b8d00fe3a5c326810d080e16b42c48b75013e2dec0df803105821f1c0f1841503a60e9c1728549095212ac178818d16de094c04c895d08da26dc2b983dd0f7504360798b91173219345c48441164901fe0798b91173a16ac032802b0ba204345c4807f057e007402181d305fa2dd2086cb9d0b562e340bc81750a6e14ec20684af0b123bfc26b867316ea0074086407f97122dec3258ee900fe0bc42548672805711f401540e981e62e443e78eb481cf03cc5c885d100ca169c2e285c70b862e245bd8b9d01ce1f3c3268e7081cf00c40738b7502ea104a015cb8908d612040f1802b16dd00a60798b9100420194127827304de2dbc5bd80290f3d026e23e863080df057c5ba4021872e0e3415080e9004201bc04d82f70bc2081410d8b7117022e6414581d485ef026c010806f062e2e345c0842900ca2e445cc864f0ba21d0c17b803b17122dd421b8f3c813700840378b71062e2e340328b7d00a62df42148b8105ee2e245cc836d01362e421b6c5ad086e1f5a074c06f004210a4032800701d103260bc817b10da006a037c0c900dd0b762dc84c281930b740648064815702ac318434d869a3a521afc15117090c5e01089bd085203ac22c42dd800e00cc02340e78b6a0bf41b640c981ce0322160c0310b723b4a13ac17902f621a400d426d8d9a2a320e8c38d1d2d008601080f381360192062c10f02fd026e2ef81d0804301940628021086a3c4c136809b0876204424080f3000e00ec16e40f380ca05d40bd8743017a317c12782750baa2f9c62587a3004639a43cf409b8042031403284351e2632c404d80e981d6032204dc4391982001c01d8c11029e2f446184021804203cc632804f018a320c04d8cb1004a01940ba817b0582001c22780e917d601a462786ff0dfa09d43ca87c5017a3c342358f3085830084062817902f60b0462781c3007a006a160c0c501e600846328c83009e026c6588025058201a437f8e9f0f2a16e4074841503a600ec0898c1081e700840628c8302ee1d0c01d8c110582056c0798c9d009a1152160c0d917d503ce01080c51906026c6588743007a313c2dc803b1822018401280690dfe1e5474f82c1082903a604d8cb10b720094032817502f6113c034858b0dfe093c3ca80e90179026e032817502f600fc24180bd1dc2093c13a8c4f01361d0c632409b8046034c02780690dfe1bf474f87c51da615fc3d18bea80430314031806501360074012802300421d0c17b845e8137031404d80f30e8600fc01d803d18f632e4327846481e7031404d806505ee317c0278c7b17ce0364079806885ef171473540f398f63e6c17b409b818a01940ba817b081a026c07980070092120406480bd01a6093c13a80690b1631142c282f681e7026c2d6840d018a018c1cb838d053a03cc62c8c8b009e0c5c01d803d180608dc0ae8c7f08923e5c502431780ca12040bc817502f6032400d80bd01a6070c127858b188903ce7cd80f300960bdc06c806885ef1bf438187c50fa63aec1af40f397b60bdc02787d6813703143a1803d0136034c031839702ea0e340bb82a101e63a5411e83650365026e0628743007a00ec2d6809b062e300c79d8c18862f03142d683170dfe1e5474f841500c21d0c01e85ad05810c5e2f3806902ba0c5a17bc5370a762fca04dc00702ee1f3c3e987951d3e1c0c20a8069009a0b045fc82f717a2026a160c41b058111960bb8c4b181616bc65c85d10bde1f3c74f8ecd029e190a22fcc4b1816171c076827503d60c4411d444f81a6032220dc11303a507a624080bc83c716b476a40c580c6011c03081e3046e0e341cb829b0092001c03282bf018a31946218c59176607a462f42bf88821332062c047009203146458cd318aa2f2c65c81e988761fca062c0c51dba011c024806d03d21d543818069057e0a3c4fa826d092a10ec343426d990610ec63d41e98bb2099c7cb81f283c7011c030805f0092001c036806300ca07a411d830503c6322c63d8c5917be320c5db843b099d078e0f1826d17e22fac5ed8f4d17cd09b613686fd0e061f143e9835f0f6e1fec669435f98ca31b479d8c5e860b110410b41e380ca10d410b81e3087630b422d814f18150afe5f5843b17cd078e618845b03c509b60348309057d07a60f48c83176e011c5ef806118b20124032826d099e322a136c435087631ec10bc47d1d4107a603285c7008e001c0f480611f360e34023839700c20a6c02f806d02ea0e4c0bb88f9137e258c247848b092210bc5028a07141a282c2a8856d0a0a15dc3df8e630cea06dc50183610691078e0a78c1081db00f40764129808201da076c5c704ea079a064c4811dc101de1378f6680cb01dc09480c9196a03b462885b9006201dc21a817502ee112466281e3182a085c182806902ae05840698c35194206cc02f826d08060192182c1e3182a03b46288077019232d42dc8031086a05d422f41e383c601da10bc04b17dd03b603b80ed006e01045ca8c1503c7112451b40ed80ee03b4094c44d172903b60e1807702f205ec224801b198a017c0ab8c348193110403bc07701da01dc02d8b95019232d403b8007029e055c60a87bd1989042609886f081db017c61a40c980ee01840948c8718d203b45ca80250212) (ReplayFast.packedGroup 6 0x1df626a825c8d0f1cd4343476b87b20f6c4f547498e560f6c731847a8e4b283415589fc84d709ac0698725017e06ea392c7250e8716bc5b0472584d62c4a0f2c57103c91c3e72e80e282d31c940b447078a9a1c1a386c54d074a1c1e088818284d70ef451482cd06ce034c20281d706ce0b341de838907160f8c13547019c5e101237fc315031d1bf60888f768def0f8416284048ddf02540c04697876203b22f0c6970e7508f62f0823c8ddb12740f246b181a606d234dc14d1d891a5e39381668d1b0d9c514468790021afa32dc65b15ed19ce3ba872a8ce3340435e8cfe8cb71b6457e464b86961a24367426b863609ac73a46439ae634ac06a8d9c8c7b10d42f8462181a606ea30fc0ad04ed039e30f837b05261b34073819c8c3f0ccc096819c8c0f04d419a444f8ac2113a301c5730ce917be06981bc8bbb11545af45b98fd219c22dac63f1e7d160631085810c3d16be3708b5a8b170c6c1ce81cb047e09722c2c20510163dd22bfc2630c1a185c0958b368abb0e94076453b935a03b459a453187120c6a23dc57308f5130e2618abc895702cc255450585be1dfa08dc3d9033102be08d80ae89ab1d7439844cf8c32025c6ba4495892a1ce2266c1170236006a073c12d01cd13161ad8af88987030c4f344b795e604dc4e744ab8aca063a24ac72d082d10c634d843088f7030c0cc446d934603b459544658b2a1644352445f943a03b44b3445d9cca0fda22dc03f084911660a68a9088ab1b9c5ad444f823e063a218c6970b4910a61e180b304f9106e09e8571032d105e2a98f7a85b709ec13f824505b510561ec8db28827175441d4301874e0c020f9c5c903e50e5e2d58704805316dc01442a3855e0a8a1c8c3ab0cb50e361d48e44870b0ef472b436d809e3b6a1afc0531e1903ee0b880fa86831ac4303433982e21c1a19bc1730dd902160b9808486570eb4132410d87620432194c4391e2100be01785b486170ebc79540ef808603ba048c30b012101de2e48076862f0eec7b842f78ace3de2140c0610fed09b60228ee884cb15447c342538aa2134c7c34213823a063a102c3a3056a0fda0f9c41d0aca09920f5c54d1ef503b62a880ec83d30fb40ce41e59d8e065a0eac1991aa603820c6c571026e065a0c2c2b90fc905ae1f38dd082530e441c081d704f104362a9818481ff154404a80df0e2e1c6473187831c26066207cc62f025503ce2ba81ba81db02540c240e986f60f2c1fb83290521039e19c8377066d024607f84e080ff013c75d407780861352028c55d1d5100c602b8eac805704dc09c89d280530bf40e94027804e10c40138b990bce2df42cc85910b9e03cc5c8806500562f445c68b71051e014c0f9874f0f8a3a7c3e680291d9618d423e8b888057009c1c685e30da62e842f3839316ee0d4c5b88b7d06622e641cb838d051e0a94136402781e62e441c68b99005610d40138b89080e10dc5c68b711d322ddc03b8b7b037e00c403f809100a210cc2778ba10da63ac2028c05101e62e442e8806502ea05ec00380611e0a2df45ba828f01f207cc3a78e9f0de200a404081e916dd024603b802b01e6009c5c88b89086e2e3474c8b7716e22e641cb838d07262e14048806116fa08e41528349051e1c32048cb85004e2e240798b910b5a2e642e880910f9a3bea048c0f3172200ac0138b89086e2e3421a843309de2e8474c8b77065e138c1408b9880ff009c5c4807716f600c4015843501e62e445b88437171a3a645bb8051173217445ce807f170a1df43a087c504d23c845be80610fee138c2778ba10cba3c8a03fcb9d004e2e2403b8b7b006200ac21a80f317222dc421b8b8d1d322ddc02885ad080e2e642e8802102f205d4073821316fa0a3c0f9874f0ea21e5474f87150f3e074c17882fd16ea01fc09084a90076105c5b780970122032a073c0f317222e643268a2a80ff06fc2e8817902ea048c092800705e210cc0e984e309de1d0474f8ba104d21f3c32e85ed0dde18f43464077805603cc5c8802716e22e2421b8b8d1d322ddc02885ad080e008403281750a6e14ec137807f173a039c10f845b00ee03b45ba84df003a2dbc25b80f9010227ec4b28871000a02643c9841681cf01fc01580f3004e2e445c48437171a3a645bb8b71173200841cb838d07262e14073820b16fa0a941a4828f0656193454440e780ca008413785c7070a0e4c094831f03c901fe032802104de171c01580f3004e2e445c48437171a3a645bb809f16ea0d7c10f8f88804f00ac21a80f31722019401385af042e2dea013c02b086a01947898b6f00fe2e7422e8b75004e03cc5c88b990ba205d410b847d16f6039c2f687cf1d3e1e7c4d980991671039e5cc80f30c9a2e4203fc02b086a01947898b6f081a2e640798b9100420e141c9866700fe192c021804516ea0c8c17e847d0c9a05d44c38ad3012a03d4495407f857e019201ec21f063d00ae0798b91173217440108065005609bc0148b7b1d3e16bc298402b80fe01940798b91173203a43ca802b0b260e1429b86c500ca2e6407380f3172203a43ca802b0c6a167c74f85d102ea05ec1a08b890c9a04345bd809f16ea00bc77781e3022600f451589b314de077404c80bd16dd00f60ba81eb148e261c01e809916dd04360798b910b5a00c420a81d309520bc4341407f80ca2e6407380f31722))) (q (ReplayFast.packedGroup 6 0xb34325404b809629aa062c0d502c5012e2f7804b1359021e32f86a08097034c0da804b05722d6a025c00515be034c04381ed018a02ec025814d07760b240498bb90c960eb457c810106f20f5c12e404b8322024c1d6828310ea21cc5138a1d08be154430b872b0e62061438d875d0f360924130826308ee012c0e6837b048614bc06881e90e2604b4378810b01f504060b683e10592192c202835515f207a4170812d04a21dd43bf8333047e1a1a062c3e10776024c1d680050ac602fc3628667018a0a9c15c84550c96101456e8b5d15ee0d5435783d705ea043c1808e8902fd03160028adf01260eb406283bb0ac61b1409586230c1a0f8435981771cfa024c1d680050e621d74131823f073a05dc35981e909ee040429384e104060a9237dc3bb0d89192e1ef836508090c861ec832083db07b435844d58bbe16920f6c1ed0bdd099679684d504c907b605f8a6b135a021c1dd8005075a024c0f68a15141a1c945138241021e05fc398875d04c6183430b812b143907b604381ed157e15fc049800505562b7c1dd8241075a097435782f382da0bcc57c457f8f462a1c1eb8ac285eb05b457b82f3821e0b84399817e83db021c1dd83e306ca1014049800503da0bcc57083db14f90bce1538379075a0eec12e83db157a043c0bf87310eba098c306861702562aa212ec3ad05e62d720f6c2a706ca024c1d6816d07760f8c002825d15ba2b8453e863f0d5e090417a82630a321d643af82df10061d8437d82931ef607b4291864a85eb183430b812b15a109761dd8093075a09745618b5d04820bce087817f0e621d742bf425d86ca2afc3578093075a05b400280d3048203141dd872b0e621dfc3ae82f304c6097430682f502563db405d855f024a358234dc2c907c207dc1b2840507060a7217fc3d50eea0bfa343c1ed0535021e04386b0852b0a543974087810e17ba1d7c3cb0409021e0438b5e84a31cac062408794520944535869b075e021a32dc06701c5021e55f82ab0482021a1d7c3e3075d0bce1bd82f304b90ebe1648405070605aa128ca29000a2b7c57c825106b2202a128c25114d50bfe14d81ed06650946128814d0d0d09460a6879704a20d6432d425185921a6c20b86fb012605b41d786ad000a034c08787e105722bdc5ae82e107ae0bfc128837c90230d6457c469b800a2b7c34d835506ca202e4d68a6b075e024c20b87310e5e1d743b98abf0556090408787b904c62bdc35e8e728fc335c43f08dc283070ea42a681150305106e1ea841a8fff09141f682a085ff0eac20b810f0e5e1dcc17f413d827a15c419a8e8d032d1fee0028ade8fef3a2418147e58ffe1bec1c64687800a2b8436c8adc8763154c1d8868702191e4e00b800d016d1a365b0868b16a100f601e8322800b00143c9868d0fca034c0dd81750d660bdc2b386d709ed1fce213849a8fcb17bc346c68d0fc91fbe240812a8247001c09141e78daa079a3f4c00f000e02e23f2c00507c21e4c1e08405059228a227bc1e90a7a13dc25347d78ae60f740cb47bd878219f42af86c88f770f7442a44c5898a2c4a124c09701c5028e12480a301111e661e583f68b3f022c2cf479396be1a6c00247879d8a2d7a388c139026a27822cfc107031d12162cf85990d49021e4d68b5b010e105c26a87b883cf0c6c24281e68bbb171c31945858d161b3a22ac9fd0572289a135c5dd1625021e5358093135900160698787037602fc069878703761154388817504d60f0435980050b0a0ba41f4839d0ace0f0479482f7010e1bfa2c2cabf0f321e8c3c384550e22159c1e0800506aa3ca417b860d062a063c045858516251e1e346800488ab2d7c22a87110f0e068458940af8aca0efc0574787800a034c34681ba8e230014069868d03791bb6251853c8b6b07b41a445058e760a563938164800b001405f8294890b0c6c2e5831e800b2d842d780051625052e02f814a88db072c23d42958c4200167648005034227a41358abf0f2600140d08a6b0ed609040618b61052a1d9c23d44118ae2140c3764321818616d423d41cb8e7e0df209dc3d5150d001600289ac81071e1c23b4023880a0f8c0da4005800a14141e084850dae1b0c362860d0ac611b43cc400584d628ec55e82b901260eb444c88970a0a0f0424282f10dae1b0c3628ab30c1a14fc2b181eb15521cac398871b0eba1e6c0c2847701c611d413182610a5e020c025802308220dec0e58321063a041c1748a8703a61d04388800501a204ec07d446d875a024c155824108da1e7e26a82628efb07b41a54505935a034c0de8b5f04d62afc3c983b5090a1e6404982410a0a0ba41d6831d063e072c083877c8a0b090404983ad04d61e4c0b686ad082e1cac398875d04ba1ee40e58af7063a0f4c282477d8efa05fa2c5c743162512162f78ec9135a1eec3cf867d090a2afa14acb6116b60f6c31f8294890b0f8c1da826b14d605dc0ce8093075a0904155816d0d662d845ad8b450d5e0f6c0f5872b0e621dfc3ae82df04c6162c30686170daa3c2c59a80430ac612123ddc9ad16be2afc3cc8093048209ac3c984170e621d743dc8b5a8f6f178c35047a387a60f6c57e479f8f322afc33e876b13d226b406182ab0f3e2d1c2a687e48f3f11ec39c872d03d62d12236c3ad03d611b23ccc26b14d51e5e4d886d913551e4e15982ab14d1) (q (ReplayFast.packedGroup 6 0x7c2018cc67065a0e641c7829d19aa0a24541842b08a22a1466184e502be30cc0188c12888f319c64f86b907320e6c1c78535072a070c2e6844705ea33641a5832d053a33541448a82857f00dc35c86b70386207c2e685a50b9e1f2c75e82bf19b9207e35c86b70386207c2d285cf106e3af465d48378b5a17c240fc5c70b96207c2ea8c6b18e6195472f481f8f963d44670481d8b5a16ac65e45798af20b5240dc81b12a618644a0481b8c2e18544a248178baa17c2132c3cf07420b841fb82650f110a5608882950e0d015e02b85ea9023007c79c480b809e01a2403c6bd1a39200e531861916591fee1da831d0809048e00881228e030edc38047e99a8e1af46a447e183021e8e3da85768d870eec36147978ab6063a3c3c5550a26399a3bfcf850c621ae429e477d871a1a3c0c6460b8c46182a377c5510ddd16be37185ae805300b4014477787523e0a3bac5591eb5094e1d682528edf017c7b4459f89e21d7a291c5231b3236a41448d9c8a47167c2918e068ed7178c35447638ad615b42b489e4863f132c18f4761879e063208dc0c302351d7e02f84328eb3179c2d246438a222ca206bc64301ae33f406d8d5688b7120c22d47258b2210ca06bc0d701b233ca1c4c3c10d910c761c4837f06391c260e187088e23159c364444f877e113a0b3c06702cd1c260e382788d9f183401044238b7e108a358c68b161d1a3608881648d0f151c2a18541133113fe46484ff119908e60e181c5047118ee0e1863a8ccb108400685a48c73165c2d086388cc715142a38541134d142e45e850b119118ee0e282328c431cb4195461f8b8a107222dc5c508b5181e39b81968bdf1ad41748f5e8b6b02544b6459f85160a1c7064523851e38aa1a7c50d16150ab6283850d16850a4e2838b0e851b368469c80d51af109961ec816f051909262b98e6310061d840cb86cf052604b41a741858132185c132413b945206140a685b505a606940d5813b15be0f941aa84050776167c408413b95be16d40d282d3030a0f94369814d0bde09241dd89e9055a0f6409d42ad935a1a2457c82e102c61dd415642498d1227a430389af15f62b041e9816304921dec291873f0ce9181e55f89e9135a0f64344855315f2092612481628bdf053432583bb0b3f27a455f8b5f07b219e44d68553071a1cac731818d16a1061656f8b61030a16d40d583550b3e1e1c1dd85ef05c2187c30145ef834a27a22cfc36515f10ab6395876f0c0d06162cf85ef0b6a1e1c56f83bb080a0f841e481a503562d6c31089b113d62b0c57e810f06b20b8409a8185055a29b407c8b370aa20e343958e630eea39540c941859b8606146eb4621834a06ac4f48af905c20eec30183590c3f1ce43968771135a181e1d4810f071a0c0c29f86670d890f5e39583339cc619d2146ce630eea1dfc0c9828d06650cc631f857302de0b841eb86af055a072c12088070e720cc22f7c59f0c960eec3c343318ec61b3c19882928b6b00544a7459f802a0b4c4a7458585c2072a25bc711096d09361ea824c8aff0f9436944f78b9619fa00ac01501a613dc0dd453b8b961a1228cc64d0c9236b200ac0bf002907660ec861e81ff0f6406180fe89ef3b2400a413d85c20f5409e44ab878612aa17fc13505fd084e2b083c3015a084a270c0950e1e03b2261c05d1d39042e1eb810a88f7030c0ea445f87b611ea00ac01514510236121808d04c51156020827686630cc40cb41f183823ccc0f8427384e60b621bcce3b00950dce2b08ea886031fa411542f58bc61992126c73b0ef2058a0e5c241074e1c220b1c2e106b2181a025c3ab0d7d00563c383010c42012c79482f70cce0f1c2b386b3002a0b34312864b02c60b342e1817507c2091473e839d0cc616940fd8e8282c7001456f8b6110222be4170857f16b62afc4f480c302c611ec1b987390e7a1dc438d83030b3e037a00ac2f71e520f1c2b386b3002a072c1f082c9080a0d541268b6085bf14b433a424d800a2b7c0028b5b05be29ac15c86af0c1a170c333817513d205bc1ee824d0d06198c1ce823f15f20b841d385190efe022c3b7818f020e0c0a16fc5c30c6a092c150424d95f20b841ee81350c061cec3bc833500a21a320e5c01516c2072c1bc40159e520bdc1e3817507be0d9432582c916c21acc00a81cb957e27a40b1824114d5005635782a70b8600145348abd09862b744f381cb074e09043b587bb02de0b7c39e82f5073a1d9432f8609049a09743418635001e0054028814686f70d641814379800a2b7457b82e103971abc0028a69157a130c56e89e7074e09043b587bb02de072a190c0ad031d0c0602581a10b150bd639c873d0e121d9416f877d052102c60ec80b085e70d5c22e4261878a0e7208ac3a9022a060a12ec37b05be16d4148404b809617ba128c359066909263bb872d0719012e764804a83db3a241c6403b80760482058c0b104ed0616748863a8097012c2f740e7802a002c05b404b809611e4073416b858609140b540df8566037a0b1c2b30641042e2b7858481cf039c35840f9878a03e2073c0e70bdd04060e181c50469039e51487fb135a012c080878710222d8455f810b07c6039a08ac1150fed039e07382b316b5039e2bf86af07522be459a853b012a1cac39882f30ec21dd438d80df051a039a085c3b701f1040602580d1876e) (ReplayFast.packedGroup 6 0x2f3202ac00100aa013c133830519b9015632a841280070c441364001800600f411380311726319c10f8c85009e33545f685d904ce03643aa85f50e060002001c03d044e00c45c98c67009e087c6428055196610e46618cd50512099c3a8871517da03640658081178a000c7598c328007000c0c8814f182603ac0c3888680ab10d40a58ea1060e00f4113821f0a6a14e402a826d06260c4426d84f10912147a0a5c03d044e00c45c9821f186601541368311029e304a04fc7eb0bfa09f202ac5cd00aa39ac5e2405587320e1c045830504f900f60a58171007a027c02a86b90d6e1ad40e181f5085632cc20385a50b4e171c2e581db19a2335c11184f90d3d088e63381c1071e1acc1ca834b19b2176c1968f150cba1d5c5808a4d0c22163a0fac5e3007a052c633809f071e0e541a58cd9065a1acc35a8aff16061b64580417395da0d6c582414b8386052a0b8c03d0062070c5c9814b8b8203be35c86b709a900f604f8055006217a411d803d01de2dfc5c5814b00a62dca0a5c0310baa1adc35a814b0f9a1f1476f8f4117460c9c15f414b806216b42ea82690bd903c60b8817316da070437a40ef807a00c42f4823b013e01540e180ef18c2013c2ea80f11e2a1f143e68cbb03e2089465b40f18d6e1ad465f822309f2178c76b85a70d5210d419381f481df16b421d80ef0f2a1f3c2f888170ba231ba077c055013e03c4137843b029603bc18f8c73005e300218fc43b0b5a1adc35a804f03ea0c9c11084f30ed5052e2d6843b0d2612a402a809f01e209bc0e1804101fa0c7c027816103ea0c9c09381df0d720e6c29a814b05ea13c4666431f81fa010435c839b0a6a070c63a82f503be049a137c43b0b5a0e3c1ca86890ba60d2c2f887cf0f9a1e543e28f1518e6017c194802f18c630042788eac81e310ec2d686b70d66172c13785d30be21f3c3e687950f8a1a4c78a84a901e109be2e5843b0b5a1ae435b839b0a6a1acc0e185a505ea173c2f887cf0f2a1a4c07784a906321a12111c6b9073614d417a8cbe844305840ad8c0e81e31a1418c815b180103be0ad8c1e807b1734018809f0d720e6c1c78535072a070c01e8b7f05ea0d2c5d1832d173617340e185350d720e6c17a8ba30d6a1b34581403d8446027c01885e9047608842e686b9073614d40e182f5007a0c146358079198e013c21e87f0807b0e1c1ca80ef08860c1c265803d04da09bc0784223813e00c42f4823b0442173435c839b070e0e3c29a839503860bd41a5822301de110c18384cb007a09b41668ae3162a0d5c57f4223885617340e185350d720e6c17a85a90b9e0c7c111816118c50c7e0b08ccc84471f5478a4221844a173435c839b0a6a070c17a822119d6191c03c42218442337463785a9009e1f2421e8ccb01de056c60d42218c8e058466380ef01e3056c60b409f80622e1c62e809f193210ac65385df193e03c42158ca70bbe327c2e7830503e2328a04fc6b90d6e070c04f8c9f0b82135204fcc5d00aa00c45c3809f1956176c2f4843b0476329c0788e710c8e089465140f18f9a1f141b68be4813f1adc35a84f90bc61a7a02ac0310d6e0e3c35a8395069201545c38c2b013e32ac2f181570d5213bc64d409f806201545c38c5d185603c41118c9f070e0e5419287c50f9a088404f8435087a10ec64d8c9901de09b418f8306813f0e5c654809f029e3022110c0f10446015464f8c5d18560c943e287cd0baa09bc65181f1194d083e00f85a90fb901560788223041e015411480f1041e01541978221044a174c02a8f150f8a1f340f88446865f083c078832f00a9111e0aa8c36865f055461d42258d721acc1124055844600c45c98b7f16f20154134c2691735015619287c50f9a1d4c3c08055065a175401887f10bda10d42c185ad0b561a445c58b9f09ca0c1c2658b8e84d31ae43598647172e089613785dc841f03c41118395071e0d2401886b70d6a083c3db8ba2841f088411285e3041d089602786b90d6e1ad40e1842b0b4a169c1128229065e1aa42778268865f3dbc62042698d6e1ad429c86a109f508a60aa8c32844b1adc35a822519b232cc354843909de330a112c6b70d6a10f421d8cbf195e13bc354422182aa308a107c155188107c62d485b081e300c411d85df038600c411d85c10d721adc2d240ef8b9a03ba067c65900af29bc56282a9162900c6018805b086a03c2018c229041e088402b80311909015e06787c5044a088410781f100ae09a42ea8ed917ae1f0c5f2426980ae083c611822518ba0e541c783490442033c0f8826907321f2c2f18c75053a31bc197844708a22a0c1458bdc8f97207c02d86b90d6e070c2d285cb18e61f2c63a832f0cba1a4427184e508661144631481f8ba631d43e5cef3088f056463142bf8bc613e43544057806e113402b41f18f8a316c63c81f1192a3b7c0298be083e31f1463c8f57184e113476b40cf8442083c11487cd03e2321462d85d50be23c0c2d68c89019e31f20f8c7cd041e0afc0f8442b8d721adc0e185cd0b4907c6114820f0063319c11282210d720e641cd838f0a6a14e40e18447196600c466c82f51de6172c66184d719ae12bc226829b17da0a1c54d40318452083c1108225088e32cc2038c67193e1ae435b838f072a070c34485db065a0d2c01885a50b4e171c2e58cd119ae197466a82890c0a))))) (q (q (q (ReplayFast.packedGroup 6 0x9f631784288497092c30542798d321a542d2426f8ada046a136c0930f3e3df2134c505032d099e09b8410813b005441040818102035404e8308847715b4303857684531a942f7869e807f00fc22d84250b921b22084c3b50211089e01c841e844b08941138a430c26291a113c6190c2a2b4a112cad71492185c5724221800208846238bbb04b632220e5c1cb0f15088e17e8ba884430004111822118a5088e12b82551791088612c8bb081d703ac05d41818222060210fc00b0fd9085e3d687a08423091416382a084170f7c105420f814e09da106c3ad0e0d082e1b0874683eb0f740c641f18592192a0f1c16f0d5e0f7423641e187c23a3a0edc39903b5077e22e8760819f0ed406741dd812a027e286809e829715ac0a541db800209e20c2c3ad030907061b3840481070b14041418f82b636f20b8c5470295059628381310ec1058e1e28e92829715dc3da877682631cdc2bb412987b211ea084c531080903f609a83591b2503ee6b08d5f1aba0be412b86be81ef1594054818e81e30f1c0c740db8ace03ac0c740cf86c23a1a066c12907090306174836107be0d2204fc1110fc1026e2a8877c810b0b14745408387c23a0a02bc2570581015634b804d812a380a022c5910b3218d201ec5590df500c659486db164d000e3298f368003000435986b5000500be0be81b6800728c451786d9145500061cc838f072a00c400082110416083400184350bce0a04215803d008a2e4c21c802f1985011621a82810bce0e641c78395087610dc0178b8e807b10d414085e707320e3c1ca8b8b196610f4657802f8542167c277834c8007070c000804503be07842e585c70bce015c02a803d041a082c10885350a72000c6428c7919223224026802f1d32135c042404d8c8e3232001c1c3000201140ef81e10b96171c2f3805700aa00f410682110106013404d8002809b0004108820d007a070c02285c70b96015402b85e703c2077c0418229193d000e001809f088d000e615804d00063cec653409f805e055461f402f8be61f3c3ca807f005e083c0aa84a917f63d4c5d640838a6a14e474c84d70106021404dc6550c9e3372041c083193d021601280831952326c0668efe81073b8c110405780aa00f4000820d1932179c0aa8161185e3a6465740558002070c2e680458d721adc3ac403d8002082c10880310d721adc0e18b931706179c2d285c7172e19542f987cd0fbe2e6c5c18b93172e19542e886050c8a2dca001c0250fa61c0c03480d917c90006018803d043e00040018c5b16fe0154630843b0106318c0b88c73008a31d41cb87cf0fa61e54381807f0952015a022c6b70d6a0112041c43b0d720e6c29a81c3010631d417a85c70b9631ac6398655019a0ca2041c43b0b5a009435b86b30ba61c142c487cf18021e54188807f1dfe12a429d8c7280af00940178c0100820c44092812701fa308c026818700d2036c5da4055800600f410f8c5b00020e641c3838f0b9a0a74637864f060a39ac13e826d06ce015a001c0310002000c01e821f170601543e687c51db22dca02ac003006201545c585cd0002175435c86b301063c0c04d8b968107000c0188055171600f410f8b830002175421a80830bda16ac0b88b9e8107195410b8b9680ab00c401e821f00062e0c00085d50b5a17b43278b9a808b178c277869e800701543e287cd0e9e1e54000803d043e01140018171010631f464083291921020e40e85d5102e17b421e864f199501fe2d6843b0d25000e35b86b30006052c06040038d6e1acc0a585d5000618f410b4003888217341cc83870a6a14e4183833b09b609f4001404580aa1f143e680010baa00f410f81c302e201fc02285cd018217f407880830caa17b2041c399071e0a7466e864f05122b1203fc03d02e201543e287cd0e9e1e5400085d5043e112440e807f08761c2c349407f903a31f465d864f0bd901560278001007a087c02a843d0876020c0b8809f03ba077c0eb836700fe021463e407f818201fc14181c30bfa033c078c5d503821ae41cd85351922322417a8c95191a197432381f10c0a235c730409f81e2027c63e40f184ce32ec04fc26d008a0e641c3809e818316a42d5830519c1020e64082671995015601e86b70d66052c027803d043e000402a80c104ce03c40418ce881e3013c01e821f00020154060808584ce32ea041c04f007a087c0008055018203dc3e9870310221f3c3ca87d90fa2207403f82851db217547a083d303820d543558407004a078c349802f096a12b477f880b01e20acc15782ab01061f1c173865d0cd219ac30d808508d21bc4098833909910216084847706fa1e9c1d987350301020e01e821f0002015406080f70fa61c0c01287cf0f2a3bfc027881d0d2612b425a802f03c6101c40887e700fe0a141338ed90baa3d040e083550b1a119c04181090c1e1dec33782e102c60c940b28723010a03ec3784163800201fc01e83550baa013c7a083d305c2058c19a812d071e1acc0ce89f082131ca419b810902c9020e2338083068103de40e881681831754027807f038231f42d68171192217c42d68025080e1f3c3e987950e061a4c0178069095230140208311024e03dc37880c117c105c635b86b302950156000803d043e0154646836d17c1052e18984f680ab013c13380550fa61c0c40885cd1cd6) (q (ReplayFast.packedGroup 6 0xeec18b8309063e18341fe839d047201cc0138067091a032211cc59d0b2e0034009830f092617e403a8238863f100c184430791c6227422f885a817b0aa40a682a901a60c4c05e83f30f4a0b041e283c105b20c1a187c5a10b2e0c5c1668634817b071c0e182a7061202f41e282768613071c0e183bb04ee011a163c1770d660d32154c8e30dc223520c4c26f0186363a0b3c1c903860ef418d410186b622ba06dc093012a2232062c0c502ce06b4468804702ce036c0c485970b4619fc080836b06220fac14dc3531169036e02388b5018a059c0d680db061108162b6867481b703140808189061e059c18a80da82cf03140c4810106aa011c16388b5112621141d1816706c619f445788c907961c34396878b0535059e45a884506aa22a410283a3034e059c468889d0eee0f3415484d2840b211400c800d024222d41d1885b036e0f3c102430d85520fda173c33911690b060bb8330818b0314413418983120cbc062810106aa07240e18893104e0e8c0d3819f02ce2344422889d05520f341fb878b0e5a396c3bb810711520c8c1e082c08313216c19780c50202011c449882703120cdc46f8559035a21141d183cf06aa003400c86c507820484102c20505370fdc15b88d4840b1e243c58e630e5a1d8438688cd1192144c192418991a206dc17b82c082cf07140e383ed05350316080835503120c7c1978167061a041c0698385112622bc1d182b5075e0f2c3c4878b0f1a398c3968727040a061c1ca88af002600640a2885b026a35940628192840b0b9c0bf884482cf0cbc080831f0312034c1c28355008e07240e18205058e0f04191867d112622bc46482b5075e1e243c5878d1cc61cb4393870d108a059c1cac1a3066200141a9c6e311c5059e45780d3002600640dd814510b604d420d8dd902ce233428b88bc858f0ce4197420581a60c7c10282c7091a0c2a19cc8df066f1b9c46a42c7800a13fc213850a840b0c7c06980470392070c10281bd000a0efc191867d058d081627e832f063e034c00681c90386005c102832309ba0efc1e0889311be02d415a830b083218e426788c2861716742cb81c5001a004c0e1830a840b034c2ce8597038a003400981c3040a0c2e03a85f9046d081618f867d02020c3c333855509fa0cbc069838506aa003400b8893056a0cdc29c8e7d079208143c587f90616124c05c430b889e124c46182530616212219bc1c50386111426c43318d6a0fc473e432f808e22d218fc1890202011c1b5430985822342182c6eb11a90626023818911690be618f832f11490626080836301a60e141aa804711260ad418381890d120cc442d83cf040a1e2473182f907d60f9c471845f11390be642d83cf1cc61d8446681c503920d4c182812d11c6064c17c830886630fa40d18311067106260e381c90662238c35a83eb073a0c440c4833703460ce616388d0866f165c2d1867f056a034c0dd885b079e08143c48e630ec2233434e878701f638c2198c3d1040a1e2473186e311a2068c42d830508be0f9c44e43079152034c0068019002e02d417388450242043c6af430581a606cc188830482030c1c31d810108c622f2183c63b001a004c21a85ea81e3159c07840bd817a0ce440982b7104502f640c88b305722222023c047017a0d9c43c40bd817a21e217ac30711bd02f602385970c7602f42ce822188c617e2023c893008e0f941ef83e107c622a4471885b115e227419888d4808f088402386b505ea0c1e11188d085eb011c35988de84471b6c471422191260bd4023800d002e0cdc0d881af016a08843068307104e22a40e1884501260ec41118bb0860f1acc456882b1092024c0878ba885eb011c1c381c110f102f61b3810080e3225444786e51121011e00681c70026072400b807107760c441ce8021008e183409580bc80e3224c17a8071038e004c0e4839d02ea0e5c023407187720ed417a8071072e165c2d181c30cfe0e5412cc30704b609646fd4397801a005c07280b4860f35bc12b8d7685eb0bd40388597038e168c0e4839d080a21e41b3867f060e0e5635e88de860f00640ba800d0242070c6478c1d18ae095c18340fb91be0e544544071804239f407d8070872b19b4464407185ea21e41ff8070871f154c3f286be80e30404413859d0b2e01c42fc42f5838a070c1ca887881f7008473e83b9076a0e7c00680190386005c06980b502420e3c17a883310d621ec432810d0aa6043c39a880107fe03ea1c7c38f038a070c1cac3ff04650e3e069800d002601cc00680d300260ffc080846300e90e160068013002e05d405a804686fb071c0e483b70e121b3c1ce436d8c5e0f14384434d87c60eec73e427f8b42165c0e381c30f2618c413f432f821e20fa193c327065e239a1a4c84910821b644264341917222cc36c88ba867718c43844339856a0aec4484337801a00640d78120865f1b8446c43299046030c44d43278dba1b9c46d43258aaa16842ce85970b46127c26c84970932199218fc111022620e2189c00d002e02d407c8792862305d435983c71cf90c26061889c860f22140878834860b1b7446f42f98d3a3b0a17ac865012620ca173c8450126224a163c8b505831ba446f425185c2094209ec35702790afe2188eb885131a643684285812e02544ba42839036241c48686131221003e0078007016d) (ReplayFast.packedGroup 6 0xcd2013c02711a500fe1e38567007e03c40218077084a171413040558186037a013c055004e22da02ac1af1d9208cc203840b081201540d481b1101a203c417816d0aa215cc357871f0f3a11c43068317105a1b6441240559d9208cc0d481c508d6071c0e181c9109e015447441c988d6070c203840b08121abc421816d012a11cc3ce87a70e3e1cd42b9810d10c1071e18b860d11ba1abc0e381c91085071e2b98858838b071c18b860d091a101c20481c51182213c0338551012a11c43d087a70f0a1c7421f865901c507160e383170c1a211c357816d046a07120e3c46b080e102c20481c3046e212c474886102da02543578573038d08de36c884f00ab101c2048054846b21742b988e48387070c4258551118d07ce17b83c703e5009e013823389122312013c02711ad085e20f841d000e1c920d3c41d0c3e172436040278dc2009a026c05b00e9009e37388e111ca08cc0a68f290c1a0bdc33381a7009a227c11a82b11196009c10b88ce846b101c20584090a9211c43d087ad0a1e12e210bc6b30ab605d475440279e1e22c4794860d05ee199c10b88cb0dae009c4554217880e102c20485490a0211c410b84b8834f123445f404d809a21740d186e1017e213a026c85d009a069c4144233908e0134248882884430e941ae84d30719074e3d88706839305b40e2404d880e10242ae85510099071e1388472838b102c2048551012a0bea0e1c5530a9e20f20c5c4bf0a4a13020a2c18708aa049a08dc0950236030c1598d8e82430e34339825081f70d641ad8acc81df156436440c98ab2031474986c106fe0f042e486a70da5031623e861e81730bf42dc81d2801b00340c540b7801a0afa055c00d01dd027600684cc80e300347c04047801a3dfa00dc00d0a4d006600685a4802f003400d401382a6057c6eb400d801a051405c800d801a004c0d68272802701c443c80c5001a0db40e181c7078a09dc3c9859d0b2e071407280c9046d00360388879018a093c2ce8597038a003400c85a30386011c05b8017046608dc2fc8435002619fc09082e7076e06c41fd870904fe0274154848308d603ea009c1c5038621e403880170466031419c8367077a02ac009401780e221e40628047016e0ce40e480e5002e0d9c00940b780e216842cb83c301660cea00bc5970b4619fc0388879008e0394185843503920314127800d0032005c05b8339024211ac2ab8013076e0fec384809d090603ee29c84df01f5072603888790b3a165c0e281c3044208d2023c04705cd05160388879018a0edc384860d0042051402381c5038e07240e1827905ea039408083fb046509e613982f48027206400982e681f7165c2d1867f001a006409081c305f203ec6e082dd1b95088e30a8d74808f01c40e381c30ed2011a06dc3c10d05009e1d0802680e303d403840b9916a0c1446840b5874a134c3864071816a053403840b584e602e40388273059221ec43e86d910ed01c603880b5059a21e205ac27305cd01c6139882705b2036c03881af002a088c47386df11b101c613982d90802036c44e83fd104e003400b80b5069201c473e8279112a239c46c80930c7e2f3213cc0db104e09e4111801480e309cc2cb85a10c66003400b80b501b6209c0bb8065053609e403880150c2a1b6c46d42a98a6a14dc73e427985b2036c41381a911260c1c24a884481b70b64200882704e616842cb800d002e09e40a282c1016a0a6c06d88810c66226c30a806481b70b6420081450582003400b8279016a209c13982a70552214c41a80c3174a036c244807085530a6c2d0859703860aa441880c317b22e9412d863300c90aa6120841701261cc45d2875d01861ee442b429b91422254424885f0126030c5d2427982ea0ee40a24275893e144c27d42738026209a082c2eb020909861e3871084230f9c108414f9b92053c69c41818a9a060212ec3b70ded076e1c381da80030004623424987b60922125c37704b903a61b880e8841f0eec3ba418b9d86092c13c418994561b7c5184167878e39e431780b309560fe416d4145838e072435a83e507390406359826081fb0f0c10740b9864e0d02055c5a10b2e071c0e1827701561c2204ec37d008d009e1e782f30835004e01380d30d66003400980b9078a02741888e7d02ee1f8c1be82a702020b3416280f904ea21bc4288833012a062204ec18b0172009c0698017013a0b1c1fd83fd07c20f7c184836d002a022c78b816704e6034c07e86df0566062443140fd8032004c0a28aff10ae0aa407e88a684e70f8445186df113502760c580270139062e05c83c50582034c013818b07ca06ea0c5c0b9078a0b0401380d3061d027614d809c8173034c006801704e602e405a818b0fdd09ce01380d306260c7c00a827305820a6a18fc02701a606ec189c02701a60b1c18483fd061f0c440da42a98652215a139c3c703790406013809d81a6027205ec56d0829009e05e8027062204041f782a88203009c0d180190026009c188831307d6051405e81011e52034c18783f3078e156418f82bb115e216c44e8135018609ca18fc0190026051408080d307e62bfc42b889b026a0ca415782739b2636441b582730dfd0c4e15480bc861f0bdc0134239862a0daa05ec027035e22d2013c0bd004e22d2064c48d0bf1009e06983130d6600340e380130392))) (q (ReplayFast.packedGroup 6 0x5c60ee8b3f06fa03a40ee817100a229dc1d980bd137606844f943b3830a2d921bec17101ad0aa630c8b66846b29e41548a7282e303a476481dd167e03a476480e903ba05c40d289f282e30df40ee80e9076608d40b88ae9077203d406743b98ada08ca0b8c56d02e2123c3214235846a0ece0d589ba846b0b441ec83b30dae033c182823516050ece2b68ae902e2109c32143978c1a0e5a119cb03046629da1bec37d167a1b9459c4099865602643cf437d81d20df40d282f4873f29d43728a6e86fb03a40ee833507ca1b4c344867907660e7c0d5837c873f19e42b686e515fe19d439c872d06560e7a1d9c3b307720ed453a82d1080a0d9c0f743b9876a1b9453782d1080a0d9c51543b38ada0ecc57381c316010ece2b686e515fe070c571433596ca1b945b441dd8dbe2ce4074833500a20ec41dd83b303421b7c36580d714de26cc0ee82ab0482157c7b9826c87670cd402886df0d96035c53780bd13d90ec636f86db16c50ebe3108718866b0f6c2b586df0db603a45b18335091e2c9219ac335073f06ac4d943358a2215dc3e0872d02e20cac5718a6f0dae0b440d280cf066a27b21cdc3db0d5e16121ccc097012a25ca1cbc6670d850df65b1818513710ce63098617138d031e0638095012e25aa063c0c711d50a1614288f10132244a0ecc2ab056629ca040c2470671007e00f808082970764069814a866f0ea419b426b865e09aa1a1c34309850bae02882ea80db034c036426586ae0992136c3ad04d905962b8816486ef1bac59c4373879a0f4455843718782011c36240e986e21bac0748ac486e32a54074c32901d21bac11f89ed079a19e459c8aff0a8604d411d8511084e2c9219acaff066a2d22074c32f01d20c9a128c0b1003503a6584837107b2150c12881750ace0bdc79485c3027e19e4074834f06e5094633c856d06ee0d3c57589910dae19d41288acc86ef150c33c83d906e708ec09a8aea86e32754194c32306510c963758b6485471bac562409f8a86026404f423f8dd61b8c5b241db94e6184c53c41d983b22a4c15c8a3483b30acc1558a5282970aec15182b5147901360a1804c813b027407841438066076209fc3631ca5035e4a886df12b10146213805081631ae4754405180a20dc407c82f8814b07142fc4051864a11e4028837d01f207ba028c325059a0df421681db085e01442ba8ec901f206d42438175095602cc1b98ea301ad01462ba832506fa3b2424383b7059a192c07c817707c606840ce8023027e050c1bb80a5016208fc1cc80510cc6052a1cac9ed0dbe27ca06bc57501ad0e163288ac486fb15d43f9414b82961b6c4dd8ac902da0df20a5c9b915ce052c5b4437d8d5a1b6c5748b0313761ddc17083ab07a61cca1bbc5110061035e1bb852101ad0dee2a2854316790dde18286db0a1a2d2a0eec68716ca2ce44d981dd16910dc62ba849a86db2b1c3728ac483df28ac3728a2e80db0084036860d03dd0d8e359855f1d510d4e2a18541165d07762b581dc869b151c04f430b945a25a434b8a1e8283127c0268039006a1362082c0a1030e050408241db8d6e0c2c0ed434982f21d2a1a0c00f045504c62b6813104dd0cee6e28e1702a2376219cc0170142022219bc2e1021e0dea19ac50d04690cc63758950865f0cbc37586e916c50cbe58a86e5162d0c960798325065302fc193cb190dbe2c52192c0f306471b8c37580bf16c90c4e584809513210c3e1878948860f05e437640a5860e029400b40fb862603ec57542fb85f6277a18fc2bb055e2b12189c0fb06ba2b2a188cacd162e19b458542ef85de166c103430f92ae19b4496430b8c5a189c00c4307860e005a184c4a109f50c1e1238088839b091416181cc83b300d407841cd87860762050c0a103990c162868b4c85f719b44e542f992ae1b944a842f593e21b944f642f385e6256c372895485e71b6c36f895285d70b747ae80bf0589008e166836700450b9e76482c485bb073c163c1af1d922d44162cb530dbe2d6214dce6307420b120e7cb53161e073c370829a839f073c5a942c58f120d741fb427f8aa208820e7cb0f0dc22c3c4a58b5904fe02fc78789e31576030c03b8af4839b02b400b4027839a073c01342c18c56189400c427184e21bac3718b5484ff09fc54782bb157109fe15782b3161909de32e8276804f09fc01342bf8e921a5a154c6e5002901de03b81938d121b4203bc3cf06b604d40c9873d0e76398c3b287790f1201da139c27316ad0a6e0a68b58804f009c390427f804e1bd213ec0270de109de013868084e709cc3738b5284e709dc1398b0e83ab019c0ea4273849a122413940e180ce0382139c27d029a09ca13ec94b1352093459981a916a61a5c398879b012a154c13e8abb13c614ac08d427d8c2611da025c54b0cda012a13cc7310e36196a13bc24d035e2c3a139cb530db22d6206ec7bb1aa60372138cb110dbe2c32130c2cd0e0109463478776849b08dc00a894a846f2d5c3728b52846b04d411d423387ae0caa0e1c24d0ce9059e1228167058609f206fc5c90839009e0138ec903862392013c0df004d072616880ce838f1ad40e8853c80e301c40ce41c58b7a16ec13041c3804e1b7c46b411f8f7e15da074c49f0ac203a433e87bd023e113c78984de81d3159c24f867d023e145426d40df916e1bac46b407781d2) (q (ReplayFast.packedGroup 6 0xbc51482d1078a075c1b384050ff61c041c586771cea0b04072823d1e0101ae514802f02da067c0db82cf03ae029c07880091e520bdc08b80fd0c4a08e4023824700d607fc780419f82da00bc0e48f0f0b1505b609d816d0b163c24017416d96262b7c0b68743017e27a20b6cf63033e27a4017819f02da0dac0f887431e520bdc312801b06ba0a2410686d10ae21a240e18af8841b2adc5a782b1029212dc5798ab7185209920f8cf29005e18ac17b868305ee159c0ba8ece82db08dc589816d16b62cd456f8abf13d20f34158819f04fe26b20b6c3cf16c22d6c56f8abf056208fc0b64185862a03c204cc3ad013100be5ad8185034a122c0c2802f160e162c0cf8210830b29ac4f481f1030a08a410a81ab15f2180c39c872d0dae2d1410689ac842b08545b0418583e208a40c282cb019d06160f8822906c206140d586d7019e26b455f8b45054e090431f82490e5608320c2c1f1042a2b0c0d589b1030a122c59b4229827607c210acec903e300bc589400d83e218a400641f18ac60e2433d800c83971d9c775402f891600bc59a414b8a060a52048c7890a5a0cca017cb5b0e8600bc53589e9033e26b40c2814d157d00be3a18b5b07e611ac04884c5005e0f3c3598a6b15be07c41e089ad02ea159c79482f7064a011433b86090da213d411440919e1e1d0a017c74307e606440178091029a0d74178846b042a29a455e814b03950856178824d135a0a240ba856705ee094410a41cb82de2bfc16f81ca812302443a1424d879e29ac5a882b705360632048c14d0e862afc1ae83cf14d6024411fc7891cc6063433c8b5083972af45348add03962bda11bc6cb0b1508567948f4f05ed08464c78a51030a11620f8c2b704a5042e085841a827b1a2c09e41cb879a0d5c17081cb0121059601180e91d9202c205cc5b7017102c60118b3f0162008e011823f017e027c01186eb16a61bac2a1816513d905b61ae83a107ed052e732809187460f34186402380460ca4048402381220684764809f0422008c2a182c5076203b42b482148047027c01182110122150c0d282eb0ad2052c36f85770f821cb42a1857506ee0eca0a5c211034a0bac2b485430aee1efc3e0872d0f5603b41c6816d15c61b5c5a440ed86a626ea011c091034202442a1809f01da1b94011814b0ad2141c2bb87c10e5a0e7c19589b880471b942a18575034a09342b485070aee1f0439683b7034a150c2ba89b9071a2b9c01181ee81db024404f80ed029615a42838543073e08544d9414b834a09ca076c575013e02440d2824d0a0e15a42a185770f821cb42ba8091034a0edc2a181f105f2008c185409181da3b244ea80ed046e052c7648f2905ee170c30683c702ea1ad42a1809f0ada09c431a8609161e141c09b857704761efc3e083c907b21ecc3c186d3073a1a24274852f08ee022c0788091068a0a9454a427181da08dc0a58ec90a86027c794862505ee170c1498b0f026e08ec1ea80b715d508de07685751d9206da0a5c0ed013e08dc17a81370a0e150c0a5823a83e31cb44d9838d15c5052e1ec814d06d903b6076814b02e2027c13882110ec6150c2bb87bf1cc6027c3b18395031a19d41ec8b0303e20d320a5c0ed013e09c4108814a84e30b1c13840ed813e08443b180ed058a150c0a585770f821cb44dd832b0761052e2a1814b072903b604f80ed0423141c16240ed8ec60b141ca8543026e15dc11d87c106de0f641ee83d50e5a2c0c4dd834d01da084406b43b9827204dc4e642158f460caa0a5c13707ba08ea085c73f1012042a056c14b0429027615c8a548013002400380ad01390dd609c813711e5079e1da8149043e0ba41b081e703030b4c325416d82da1274383818102220dd21d9c9bb071a2ba21a4c349024d0dde1db802314610dd625d837508c107763588aea81d30ddc584409f81d2027c0ee8397829a2cfa0eec09f01631b7c59c409f813e03a40a68170813f03a405881a1029a069402881770a86035c19a8363013e26ec18281dd1699027e2b586df013e0d4a058c0e9029a02c208fc36703c102c608f8575016206ea11ac57514e208d2058c0e9072e047c0288575066a0eec0c482c903c20d9c03681b50ace02c20f8c335077607c40c443b194ee1b7c537433587620cd21cbc11f01ad0c9e4e1861913dd02c617b8f290b8602c47a7411f81d2053408f8170864b159c794804506e108ce1958a6e82e315d419385af0649047e0d580e9023e05c40a689f282e31b2c1ca411f81d2047c1a9814d1375047e1cb80e9059605c41de811f0ada03a41d9814d0465027e537809f16910ece1dd86790771047e07483bd0ada150c10883cb07660efc33a8ec90dae398c182811e879715b43bb872b1cc619d41d943bf9d922ba21dec3e105960eec20283550a861b7c1de8aff0d3628aa1dec603026a1ce439d872d0e4e0e3457186d716921434346417182e2053419a43b98c9628c21d9cec916050e5e074814d0d761b6c19a437b850e348a1a9c6df136505c636f8b6281d303a47648171069b2b1436f8ac882e305c429f80e9069a0eec74986c50b860d4c1bd8051072e05d4058c0b10c690e5e2a1854713390dee0b880e90a86151c0d5899c869b0dec0b8c0e91d9205c20eec09502220d340c0852b0a521cc4397879b0f5a07721bec6171369077623b83970979) (ReplayFast.packedGroup 6 0x1cc4731871b0fae038c0aa81571af102261ee806701c61c5c38c8e630e5a1f5c0c68089065625fa044c979154e0eb40f5817f154a054c5e08362803b0c5c01e85c30c6a182430685590d66246440a857307ba06bc05d88eb01320cac121872b1cc61f5c0cc818d025e04cc4a580cb011210bc1838713002e007413e415f859a0b2451f415b859a0b2451f81af05920b4c49082c9054e12344bf8a9f012609e420b40c7818e024c4bc4145924626040498a4080a30514028816102be340a0a2cd0f1bb605746dd4071850a024c4d0401f803e051430b8070828b0aa459d413f92de18544cf413b8672270430a89dc820f0c9c4ec40f992e20df44cd40f785060c5c07c80f70c2e041a098c13702722742095c35905c219b41bc4005800a0212017c2b302510036006802e822f003409d4107801a253207ec00d16bd03e6006893e81ef003448540f3801a2ada078c00d157d03b60068b5a80ef0abc061807681cb053405940b181fa26e200cc6b70d72006204ec0b1013a2c52070c47f0335035e0068b22819f003451440b785f627c2059c0b3016e1b9c36e8b64816f2c5436c8b1881672d8c5b486e1162d02c615d82b514dd00160068004811b200c30a861314b5022e0cf8958810b00344a74015801a005448e4049801a0052013c095167d008e05981670c5e0212006c0270046003457186eb1599009e00680f3004703dc2ba80b701ee009c076804901ee009c0768023066a0eec05885630d8a199c07c83b1074e04ac04582c903c2192c1aa80cf05c2081439c87710606041c24080f0811703dc0c44027804603dc19a83bb0162158c36286670eee1cbc0c4877305920cdc32580ce804703dc19a80b10776008c06b834d01ca03b4013804983420e52013c0f7066a0eec01180d701620394076817501f20ec41558241074e158c362812b0c521834178819102de09bc06183d9022e1ce439e875b0e361d9412f8263011a0a440df808b0bb2062407880e10736078c32080cf05c60b941ef83650496009c09f80491dcd038607b802301ae0cd407c83b1055603842438b2881cb03dc09580f90c1a03941d8411f8b6a293a074c35701d1045e13780c307b2072a07bc0bf0aea3b2401181ba81d30e843cc40238046003407480f39d920692074c02301e603a419a80b1077606ac2b1818101da1b1406783a90eee043c33382e106b21fda079c18901d33b2401140cf96061b7c57f40238916008a060cb1909c6077205ec6e50d8d02e62a686fc816f05c42c540af828a0492016c02d017102a6585840f1609028e3368b3c80e318545a040479d5e1ff2018c285128d007e0ed8a60801b05940548563078204ac311837105e200c400681710bc63b0a006c56307820bc4018800d0256188c1b886d7014611ac038857507c20b2c0478403036a121c2ff852100f607cc02382c7003e0ba4101876f0181007e0a4802b1bb637946f08d130876007a023c3c10256158c311842d06e1007e0be8d1302b636f40c3801e801b1b5c156800d008d028e17880310aea028c135808f03dd028e24583c10aea01c41788031037606d41f0840502560bdc2408184803f344c6ca801f1ad1016602c807280e302fc0b882f10062053419a816505e200c40f483b502ee1acc2b186c500e2138c36b84a680e3059403882e7014602a61788031029a0cd2051c2f100620fb40bb819d0ac6027e3598ea4811f0ed408f407182ca122c17880310aea073c04f81bd07da02bc051807080a3063c68940318062014427181c3022e04c41ec80a9011e0cd409b8507016e1a240f28525047502de1ef86d2811f0ed436b8ec90162158c09580f90c460dc404781ab03ce03042f2820a811f158c1da812b0c460dc436280f90dae1acc067857505ae023c0fe84a7018102a602880a91d920cd2054c1170062138c0a481c300a204c41ec818d0e7a1d9409b85070aea1b5c28d8ec901621a8c0b68de70152122c06b40a984820f6406182ab1dd60a446ec86cd08062c0c1968dda80a30cbc02880f9004501461978171022e15d40db83c10062070c08b817500a20bdc794867b015217bc30480b68153138c36b82f701e60f040a480f507b202a4011c02301d102a607b80a9020e0c6427185750a360ab42b4813704d202f46b48dd507ea095452a40bd8aea0ab428d8dd880a327b437589d4806302f417381b9039200c2023c50d060a1b7c5a44031817a070c08b8ec900a2027c1ec856d008e0bcc06182350556121c0ea8030808f027c2ba81b50aca3db417b8623085a011a0dcc0bd022e04c67648394817b070c08b80bd16a61bac58740bd839215d40dc813100a229bc4f681710aea09ac2b38f2903ae02f419841d78aea09ac794856700a229bc0b88933017b02f4074862305120dc2098c57504d61b5c37589d502620726245809e82632c2c2a08935069e04c20e1c1c905462a5208bc11703860726764834c8387045c19180bf152e1b7c54941178386045c1918ec91599070e08b81a595d21b7c5714117817e045c0b881a101d9067e345892e822f045c0d2832882db03e41d841178162045c36f8335078203e40958a6f0c1a035c072c2ab01c9045e19a83c101f204ac30680d70762076407240fd8dce26ca072c24104d9029e1e781de80d7010c210402f891600bc0d2802f017e162a017c16d00d6)))) (q (q (ReplayFast.packedGroup 6 0xcc10d822d046216fc2dd85bd001a075424881cb1c16368c14380d9053e24820e5c033001a16f42dd85bf046207547ac81d901b2072c6d241d98066075e00684910cae25420eacf591a8a350c0e5c6571e6d072632b8b6280671704116821b046217dc00684910afa00ca0e2c95112ae184c3738b08837f17dc235849b043608b42fb8025046217042be829f006606ae01c893512420ac44a84033853e00cc695852300ce248201ac035061d061e67f801d1b4d029e1d080a6827f053454a40db81b6351c6a181b51a95036e06d8e3f032e390a06dc1b7003a391a022c59b0b22011406d40f981f225cc30b813e82df269c087816195b604444c4415d82e625220a7c24507ce39bc1a4412f84b60612079c18700a101fe2be817300fd03c600e81971afd01fe09c8d4080bf35546ab81b51ab100e618f8a9505662c5201ac1a105760c42019c74d006a1fd41408007053e00e467d8d311a3e0a3c01980f10aaa1244027c1b1029d00ce67d8d311a3e0a3c14f8423006634a40cc813901e6122455340358e9a000421780350073007475b85ff1b363894711821b0c920a7c0b78e04806b00e401a8d29034a3b0201ccd3119f62e0c5c0817f00720a7c0e58d1e80733afc10d833f1df900d66978d310c0a16cc27181bf006a341401c804f1a6612bc019821b067e34d436685d704ed00ce698803319f5013e2de83150c021a0c33084fa807334c467d8ebf053e347c1478173156900d66988cfb0962054c6868ebf00670a7c0e48d1e804b124400640018002345c0128dd30386055c6f94025838637cc0008d17006637c400e8025089637d2019c0251bea000468b81c31be616fc01981ab007100ce01284571be900960008d17038637cc0198df1025e3b2c2c487cf1b7e1e5403f84a9006a37b402780251e1635b406a8d96806b000468b81c31be6065c01a805f067a109c756412f8ba237e201cc15d1b7d00d60b08dee8067000468b81c31be611040cb4001889a070c6f98001188a016c0068489092200e46f881b51bea177c01985fb046237bc03a81c31be600d44024033988a003400081c31be6122401c8df1036a37d4229817f092216ec2de8df71bf612bc0ea80331ada09ec237808d127a2cc40e2812e83ab070c6f98c450002003424480391be206d46fa85bd1bf612bc229817f1b2e12446fc8f351bda0a7c0e4c28f156900e601c81c883970a3c07841c98842089c2c880688077061c01d41c78a2600320e1c57d001907065178365160106f659c8ac516ca27b44d982bf16c506ee1d282bb09c106e61e282c105b5007621c801c836f10ec00e41b5886e00720d8c50900390666280801c832f10f400e4031850a00c207bc60d01ed06061da818080a7014c0cb40238332008a002c00506e106ae0218421034b1224006419b9d92073a0c2cdc700f238a47048e2d1c46176c2c441738a1e007206dce9301b61b020a7c1cf1eda09ca09dc13b029e192428c8d4b01aa361a0a7cd4d1b5e03546c4413b830a19343298db101aa3632033c0670039041e09d8106819f377471a81571a7501460a780cf00a100c60188a60829f01440a7815302ae341a0aac9d50dc227ca07ec6e115d103be5a481111365033e0a8815902aa342205ecae306ba2c52042ce5901de1082002c19b0ab20012034c05b02fe10ca006c049010a003405e826a804b00942d6843b09d601a205ec0bd07ca03f40678117076a070207ec04901ea021205ec049010a003405e80fc82d30e340878168829701240424139881e007207fc2b301fd00ee073803a8267127c3bf411b9e520bdc2e18e9707d6156431a81c70da213b424240d7874a04e203bc2971cfd007603b8b29003a0694582401d964a035c24480d7035e265c03b8b290266052c59381a913ae15cc18b803d0b862c7c08d8a9f07c211e431a86090542007450d414b80ee1b645944133927606c406b4077817e2c944eb813300ee3b24582413381ae06c4582813313ae0f3c1f9814b163e035c0d68e971e1e265c59283ef0aa22a7c1588173044202d456786d71641052e24480d680ef01dc49d413982720d6c0a5412f873226640498a5a80ef01dc787812e834b1b2c097407780ee2a7c0a6812e80ef2bb403b812e8097060c740804a83432b8c5b1866d1691067e0f68336833b2d947268afe80e301c451740ed93e61b644f840bd817a03b20cdc559001901c6512866d142d00c6127807100610666248800c82bf1acc0af41978bb23d120b8c95102e224d20c7c33b0027004c6dc81591b8506266b98d5f02a6359208fc11f012626320c2c6530c9a353a0c0c367063505fe2aa8ea882e31b844ac416f851e2b120b6c93506b624ba0b3c3c3064105963738b3c82bf1ad4059415b8dc226ea097c12f164903be2e480ee828b27b437389f0818307740608b1082671b9c593412f8dc22ca2074c6e11591032e2b983dd0bc2065a048c13501d2024413240c794de29dc36c8a7481330234532408981c639740bf401585920b4c00a801d859200740d489c8803b0b240ad82d3003a057c16682a7035e12244c0814512462abc1958731091a1c6c32d8aa0803b057c16982c9054e3b2400e8925091212345518ec91562025c0d78983075e196a00ec489059a057c16982c9054e007420181af017612342be80c7011225dc54c832b0e56) (q (ReplayFast.packedGroup 6 0x350c5cb802d1aa20694027c4d101bd00b60e18d47004a2e5c032802d00f20694052821700c2013a016c65d034a2e5c0328ea11a36034c254802d098e342a069cea11a36070c6a386f31a1612cc01640cf8386019c0cb802512a2193472440c980823a92011c0231c42389c00e8d2c818301840a040af82e606c45a140a5808213d2050c6e1167d027e4a886e712ad007e2ef801e80770184099400d80760032000c001001902660e5800c80ff01fc006409382360032045c17f0019021e064800c807b00f400640858af20032040c317001901ee107800c80c31554006405d8346003202cc1a9001901062bd800c807f156c006402b8ab20032011c0231c3e06dc6954023832e06d46944011835a0032005c02300160034246828080170034015802300ea06b41e181a30ab6002c3cb816700b20044100805d06d215f401f4011820a14ca005c02300c20034005802b004601d40d683c3034605d4050801100f60a64761800d0022020417782ed0686080c13a8127008206e4059407b80560f0c122807b023a02ba040c245020202ca008c2450bca081c0af8346801700ac0118075078605d400580110232179c103815f029d00fe78d80508057003401181fb03f20b0c0fb81cd00ea06b40d180fb06d6053401f80810946040c25286a9005500fe00681a300ea0b0c0a6802303ee07ec1e1855b007e021c36280b2807f00340d6836b01f6156c0ba803f0292027c059403f801a156c0ba802b09f6057c16a402b839e00ac01f402380ea008c072405b801a156c0ba84f48047008c049805a80e71234006405b801a016c0d684270099016e0068143035a01d41b580fb029a068c0e781490d4600fc01582c300b601ca015c6a3029200ac6ef8e1d07720aec098402b829203040ce802b0576375a011c00d091a008a01fc08b06ea377a011c00d035a024c03a836b01f6008c0a686b30346156c0ba803f010a02940ef829f058615f406788ff00ce34e40da8d36810b00340d6836b01f6070c21681cf029203cc0d8828d02e100fe00683c3007e084c0424093848a0f9c152407b848a3a1473d4075835e003200fc5ff003e17e2034c7f5000e3d2202bc0ed13d90126387810c80770f1477a8e930582197c184401782f605e400b40358bfe007c30040318dc22542009c1231e4d000601a81ad0ab605d403d803102e606c416e8141044e016c0268f2700ea08ac0b380370f2e00041c38ea50b26004c0c484f5043204bc04c8184806b06b402d84531e4e01ec0d18075045608c410e8797031e0e041bf8e9109f20d2a018c05b00620f0c02b4031835a06bc180804d1ae6164c71482830062389c01a8b39012e29ba018c0d3091a019c695807b034608c401d80311e1e016c03a8ea31d22063a01dc1dd00b6015a01ac64d1c5500c601d80d3015a0b646b9803500620e6459c403b81a60c02018c0d3006a0e6401886e1023d00d602d8057078e02ca019c503093a15bc09b81f50e761be4273400f801e039c0a3401f8b761704019803504c216ec00f80650b7a170401980350076052c24485f70b2215f42bd81af017601240238bc91b0605640ef8d6a809302ec0238d7a803f012403485bd0b8200cc01a803b029612242dd86c30bee024c15382cd002a03dc00f81a9020e15cc066c0670251024e0a586c30ff61c040d7822501ee03e4033810f0752031c35e809303920222024c0690b7a170401980350076052c24485bb0d8601240668701035e02ec12c80c6819b164403480350b7a16ec36185c1006600ec0a5848900920b3400f80f7002a0a9c2df85f70b2a06a408380c317ee06fc5fa8db50af21b3434f8db6809316f42e08033006a00ec0a585bb0bee164471c8ce100ca15ec024815903be37a2034cec9006900ee07a8491022d00d62dd85bd001a3d6405980350066170474b8f0f063a03ea01ac5f702be00cc2df85bb0b7a16440068f59092202cc0a6803b00ca38e40e2822f1c3202b406680690069071603281c503c100ee2dd85bd001a3d6405985f702be00cc2e085bf03c600ec0008c491bfa08bc0eb81c58af23c3c23286d0807716ec2de800d1eb2122424881c5016600cc2e085bf0bee075411780671a7e34dc35e8b3d08de33bc01d831d1d2d00ee69f86bd15ce0bf401d8d0683ab003424481e30b7616f47ac80b3092217dc01985c10b7e385470d86bd12ae019c69381d903aa3a5a0ecc1d9060235c20f1c5bb0b7a00347ac80b3029a12440d541178ff6045a0f0ce371c66007469e41df9d4a1d7a0eec22f043a0e0c1bf829c83b7184c59741d988de096c52e41d79bfe007468c41d586fe38ba0e5c57d1a5506fe6cf8dab1b4a08bc00e8d00830f087c76840d996162d2c3738b4880af3a8c7928796809315f472540338b7608c4116821b0066061c024805701b234841438d4f053e0e1202bc049030e00cc10d85bb00ae0a2c1438e1080af086c116829f004a2482024c033046217042dd85bd03aa076406980491eb2195c02b880716c5015e0198657030e072c10d82310b7a169c02b82570e821d143e287db0eda06fc2c0861d0b0e0d7c35e8d24837f061c019821b046206fc1f982bd05160dea0eac187006603640ec4187839600cc11885f703aa075c2dd81c3030d075601982310b7616f40ea8cff00923d6432b867116c507562fb80668397) (ReplayFast.packedGroup 6 0x164028807500d20044599847900f2299a034c06700d2276c4af807908f22712034c1b100ce01a44dd8b3f00f211e453b4079875a01ac05b4069826e0f840fa80cb0e7a0d5438d825d008e0214153806b080a0eec063405180ce27b45b28b53026e07d40d880cb0e720d54396825d00ea01e44d9401b812e006c0a680b30dae01a4153809d0ffe03b40288b1516ca2b8c09e808f1455014604e80510ca22c640858a19011f05ac06740698036053405986d7012e01cc034808f01da029c07e8ae2811f01cc0a680b30dae01a402e80a300ce06c41d2808f016e0402047c0bd015901a603480ed00ba019c0494069959a2c2458c83dd00d2002c52a8067031a023c6a9808480d32c641ee809b132101560748ac4803701cc0338039012e0264034805d0036039c2b880cd152a2b143738ac6803700e403980550dae0bdc312801b0bc61b4407685710142033454a40a18ae2029c0668a8080d300e40528049017e1b5c04980a300d2021404680a11671024e58a899116322c2407980c880d31c6c3c787190e5a00e40518093074a0dcc03483f68147056c4d94049816203540468049162e036c5b14099812e01cc0d880390102000603381c30132028c00080471ae5012e0cc81391af900766b48ced003a359a002c04b0009039607c8004804f06f40024025804a009a071c0f50009032606480048027009400940dd804a061a06dc1bb00090126024800481a300941a040cd819a0012007c025001d00e601c8004818704ec002406780ce001205cc025033502de2708004816b00947b5408981120012017c02f0009027604e8004809b009402640a3804a0c02023c025008d027e012814080db01b40024097804a073a04ac0dd0009024e2ae80048123030c002408f812e0012046c0950009021607180048103009416c406b85720012028c2bb000900f6159800480670014040860d08f23b240198ac9007a1bbc3958a111cc603443018a8a807b043c0888a810dae2ad2019c0ff000900c656c8a25011e2ad2010c175017100160128005004a00c40d2894300b201d40498551011a23d4040803d0c1a199c2e18033129601cc04886d7038e0214496801f071a1cac73183630fae0084014812d080601ac0284091804a06944a18031129202dc09c811103161ea43d78e630f36180c23a892f008e03440484033804a00c41ee81a5128615443be80330145024e01288ee806300944ac8ec90061024601288fe80630094002c935004a0fcc0b88025000a252404f83f30dae24b405f88f5029a3c3c49081ab012224ba002c073004a027c0188959006a06944a181390952034c0a68921079a0fcc0d58951016e02ec28e8679051224bc0b680b511de02fc794809311ea18940488005125902ee71e864d1c8100c60128030813f009404f40b99cde002a05bc02502b9028e49686d71291023601289510db2255a001c6b3000501c603981de808b00ac022403b838e00ea008c01113510156015816280a700fc0b3404b809626e404682f10096014c31b812503061cc438d80b90146068405b82f100a601c404a812500aa005406d8025017629d415c8d5e81b70bc40388015158e093c072825c8173070c6e6807302e502365a5804b809602e42a980db011a041c06a86131446067c0688af0820f0bc40ed81a081b7154c1c687310e360eac178838f01aa068404a86d9169a053455a805501b502e64d2804b804a012c08680b9072209cc33c80c1136502e606a810700970094086866d0756012c05c80d504e6184c30c8679018e0344515410d821a262c02580d50c262bfa086c54b0cda044c1d5812b06b20b8406a8115020f184c4d9410582a605446bc41039ac2356c0ac8d6282031b841cb406980d22b5207dc9b902222d2a07cc9a5156a277c5a682bf169503de012879081eb030c09f40b181622642067c0cf15fd02e60e980b8805b009401640f38dc22b34087899081db05544f640e7828a2752013c0271672254404a89b2804f009c05f8170804f0c4c3708f0f004e056a056cb39015a2b8a05bc059016d03961aa81c1169629d456382e103060f84122872b00b20bfc05b40db80b2277a06acb3d004a250c06a80e7167226742a980db004a250c072857f0d120f9402c89db01da2884079859314ba02ec02382b9044503ce1db80d1080a2bbc1b383d5026a048456a40ed804a250c4ce82a70092011c1668a2081cf01d406d40e5967e1b6459e40db9672059458440d580e6019a053c35d014d034e01581a6819f2c0c3708aea8193025438786ee806b00d436840c18db226ea056c55102d1004600882dc81572e4c5c581b5171d029601281b2810b071c060407984662ce2034c35d1611019667c8d85032e362a029c16105e2044c0b7404f9a2634440da8d14805b0b640568022805300a40168cc1003a32c2016c197036e32b2014cb91171a06d45c4400380062e7a003c007081a007c0e180da800f0694016800719a232dc2df80aa800f001c0168065004a014c02780290116021407086f31d82391c6c38dcf1b5a394406a84b3129100a6032804f1d420a0410b8069098e00a2029c025000e019403381c31c7e055c0d88de30192252a014ce011b5a393c7078e511b9e014c7348028800f00b40328d431a962e5c2df81a5083a108403080071d521fd2016c065019e))) (q (ReplayFast.packedGroup 5 0x1fa407d40018002001c4af80590006269403981a5133a04e44d98005015e019c28e800d1322034c05180350175001e0398003000a02bc28e81a500ea017407680e713be27b44ed8087006a04e405d400180e6000c00280af00ce14740c88571026e006403a815f000e00045a480d9005e002455a400780060014039801900ea04dc2b880af000e002c0c980168017000c03980050a3a01d40af8191015e019c05980090072033400a4009801600840048149016a344a00cc571032201cc03381a5136600bc4bf814d014601a44c84007826e01cc0018005015e000400c8972800301cc0018005015e019c28e81a5007e05d403a815f013a0004040814d0166001c069804504120d44038804e8033000c00280730a3a06944d9899d01d6011c30b804b018a360a00bc49d04ce06541e780e2800b070c002401580aa2a52006c0b30092053401c400780ea3ca4059400580e6007c0d28003085e001c031807d0bd63a8c01b800502ee0e4c0ba806d03a202940c082cd059201ec01380d500f2005a002c041000e06942178f250006089c006807500b23b2400a80d500ae001400d805f012200c409c81731af90056006805900ea001c21785eb006e06947518f2500fa000c11386b300323a94023807b00be0d9c0848103002a04140488d6902e6277a006c1a5000e10bc7518f25085a057c27a8ea50da202cc026800d014a011c04e81e901020622003c42d034a000c00380290056007401f807500ba016c75286d100ce02cc076804f05ee3ca41e3800d026a3d3c016809d019e0ba403b8022803b01040d2800700520074075801901aa00ac00184f50da202cc02c847901ca019c03f402b80ce02aa00cc42d003100760038029085a069402180d51672267401586b31d4a00340238a5d007600741d6806b007a02240a98cf28087001c0148003003600ec09c8b49007a33d43268cf6807b03c40db8d80807733c40788d7c803710b40d28047011a005c00cc02b0d663a940064017936602c44dc8ec90181001e0d2800301a6038406286f3083e037c06a800701862d8c35e861900ca29bc04680531365000e039801b034a00f40338061038e027c00f842d085e000c036801700522e34201804300de2e12001c1c7003e022c1b18019172602ac01d85c90006001a01ec01b02be03dc045401b834a006c76480730036019c0088075007a2b145b28b3913660234042805913d902160488094807b01cc00d801100ce016401e407980f2031a01ec051006627244ed895f00ae00f436b80b70752272a019c571005e2ab4564897f00f21b6451f8033158d014655d89e316b215cc017401180ce) (q (ReplayFast.packedGroup 3 0x36f41408ec9008e03bc0418032801705f40398003000a02bc033851d034a344c007821f19e61b540468d0902222cba003c00102fa001c0398003000a02bc033851d014a002c6a0800d00fe02a406d8b48801b069459c8b090dc202fc59f400b800205f40d280730006001428e80a5015e0344009800b165e2c2408880d71ac60094577400b800205f4003807300ce000c002851d011a012c5a480db16150026000817d000e01cc0d2800901a20164000817d000e000c00280730a3a06944ef89db011a012a004c07300ce000c0d2805913be01fc4ed400780e6000c00280af00ce14740d280c5044e1bcc06f80d31a12) (ReplayFast.packedGroup 1 0x5034a01cc000809716a602e402c801100ce0142000c003000a01cc28e81a500ce02bc000817d000e00240c881370016034400980dd1ad2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22789 : (runProg 6 (evenMask 217) (s22789,get4 s22789 0) p22789).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h60 h64 h76 h80 h99 h103 h104 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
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
  have u128 := (R u64 Z3264 64)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s22789 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3879,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z979,(R Z5327 u20 20),Z979,Z979⟩,⟨(R u80 Z1646 80),Z6184,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R (R Z2680 u120 120) u124 124),Z7552,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z195 1),Z4314,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1147,(R (R Z5518 u60 60) u124 124),Z1147,Z1147⟩,⟨(R u104 Z1966 104),Z6468,(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R Z2995 u124 124)⟩,⟨⟨(R u65 Z446 65),Z4799,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1329,(R (R Z5705 u60 60) u124 124),Z1329,Z1329⟩,⟨Z2244,(R Z6745 u71 71),Z2244,Z2244⟩,Z3353⟩,⟨⟨(R Z693 u16 16),Z5113,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1485 93),Z5982,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2491 49),Z7016,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4030,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1027,(R (R (R Z5387 u20 20) u60 60) u124 124),Z1027,Z1027⟩,⟨(R Z1761 u97 97),Z6238,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2760,Z7646,Z2760,Z2760⟩⟩,⟨⟨Z281,Z4414,Z281,Z281⟩,⟨(R (R Z1198 u71 71) u119 119),Z5549,(R (R Z1198 u71 71) u119 119),(R (R Z1198 u71 71) u119 119)⟩,⟨(R u109 Z2121 109),Z6514,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z3047 u124 124)⟩,⟨⟨(R Z506 u76 76),(R (R Z4823 u60 60) u124 124),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1357,(R (R Z5771 u60 60) u124 124),Z1357,Z1357⟩,⟨(R (R Z2294 u76 76) u124 124),Z6813,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,Z3403⟩,⟨⟨(R u80 Z806 80),Z5164,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1501 29),Z6022,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2517 113),(R Z7121 u71 71),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4174 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1044 29),Z5429,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u104 (R u99 Z1845 99) 104),Z6288,(R u104 (R u99 Z1845 99) 104),(R u104 (R u99 Z1845 99) 104)⟩,⟨Z2802,(R Z7750 u119 119),Z2802,Z2802⟩⟩,⟨⟨Z303,Z4587,Z303,Z303⟩,⟨(R Z1227 u20 20),Z5579,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2162,Z6630,Z2162,Z2162⟩,(R Z3205 u128 128)⟩,⟨⟨Z554,(R Z4872 u120 120),Z554,Z554⟩,⟨Z1396,Z5816,Z1396,Z1396⟩,⟨(R u45 Z2330 45),Z6841,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3488⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5213,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1533 93),Z6074,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2552 113),Z7212,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z4247,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1118,Z5480,Z1118,Z1118⟩,⟨(R u104 Z1862 104),Z6412,(R u104 Z1862 104),(R u104 Z1862 104)⟩,(R u113 Z2927 113)⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R (R Z4723 u60 60) u124 124),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨(R u29 Z1255 29),Z5646,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2188,Z6680,Z2188,Z2188⟩,(R u64 Z3273 64)⟩,⟨⟨(R u12 Z585 12),(R Z5073 u20 20),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1440,(R (R Z5867 u60 60) u124 124),Z1440,Z1440⟩,⟨(R u109 Z2362 109),Z6906,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3536⟩,⟨⟨Z925,Z5298,Z925,Z925⟩,⟨(R u93 Z1581 93),(R Z6124 u71 71),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2605 113),Z7355,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3885,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z988,(R Z5333 u20 20),Z988,Z988⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6192,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2714 113),Z7573,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z244 u71 71) u101 101),Z4326,(R (R Z244 u71 71) u101 101),(R (R Z244 u71 71) u101 101)⟩,⟨Z1155,(R Z5528 u120 120),Z1155,Z1155⟩,⟨(R u104 (R u103 Z2058 103) 104),Z6476,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,Z2999⟩,⟨⟨(R u12 Z460 12),Z4806,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1341,(R (R Z5722 u60 60) u124 124),Z1341,Z1341⟩,⟨(R u12 Z2251 12),Z6757,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3368⟩,⟨⟨(R u80 Z709 80),Z5125,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1489 93),Z5990,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2496 49),(R Z7023 u119 119),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4039 u60 60) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1031,(R (R (R Z5409 u20 20) u60 60) u124 124),Z1031,Z1031⟩,⟨(R u103 (R u99 Z1798 99) 103),Z6251,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨Z2777,Z7668,Z2777,Z2777⟩⟩,⟨⟨Z288,(R (R Z4458 u60 60) u124 124),Z288,Z288⟩,⟨Z1203,Z5554,Z1203,Z1203⟩,⟨Z2136,Z6524,Z2136,Z2136⟩,Z3051⟩,⟨⟨Z510,Z4831,Z510,Z510⟩,⟨Z1362,(R (R Z5787 u60 60) u124 124),Z1362,Z1362⟩,⟨(R u45 Z2302 45),Z6819,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3437⟩,⟨⟨(R u80 Z813 80),(R (R Z5180 u60 60) u124 124),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1506 29),Z6036,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2523 49),(R (R Z7154 u71 71) u119 119),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3707⟩⟩,⟨⟨⟨Z88,Z4182,Z88,Z88⟩,⟨(R u93 Z1082 93),Z5441,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u104 (R u99 Z1849 99) 104),Z6358,(R u104 (R u99 Z1849 99) 104),(R u104 (R u99 Z1849 99) 104)⟩,⟨(R u64 Z2842 64),(R Z7823 u119 119),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z321,(R (R Z4662 u60 60) u124 124),Z321,Z321⟩,⟨Z1232,(R (R Z5585 u60 60) u124 124),Z1232,Z1232⟩,⟨Z2175,(R Z6638 u119 119),Z2175,Z2175⟩,Z3209⟩,⟨⟨(R Z561 u76 76),(R (R Z4886 u60 60) u124 124),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1407,(R (R (R Z5847 u60 60) u120 120) u124 124),Z1407,Z1407⟩,⟨(R u45 Z2334 45),Z6866,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3495⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5232 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1553,Z6084,Z1553,Z1553⟩,⟨(R u113 Z2556 113),Z7241,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3773⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4258 u20 20),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1124,(R Z5499 u120 120),Z1124,Z1124⟩,⟨(R u45 Z1880 45),Z6430,(R u45 Z1880 45),(R u45 Z1880 45)⟩,Z2952⟩,⟨⟨(R u80 Z393 80),Z4731,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R u93 Z1281 93),(R (R Z5651 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2212,(R Z6692 u119 119),Z2212,Z2212⟩,(R u64 Z3280 64)⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R Z5084 u20 20) u120 120),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R Z1460 u76 76),(R (R Z5872 u60 60) u124 124),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 Z2383 45),Z6925,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3545⟩,⟨⟨Z933,(R (R Z5304 u60 60) u124 124),Z933,Z933⟩,⟨(R u93 Z1591 93),(R Z6142 u71 71),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2628,Z7389,Z2628,Z2628⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3986 u20 20),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1019,(R (R (R Z5337 u20 20) u60 60) u124 124),Z1019,Z1019⟩,⟨Z1729,Z6210,Z1729,Z1729⟩,⟨Z2743,(R Z7623 u119 119),Z2743,Z2743⟩⟩,⟨⟨Z257,(R Z4354 u120 120),Z257,Z257⟩,⟨Z1169,Z5537,Z1169,Z1169⟩,⟨(R u104 (R u103 Z2065 103) 104),Z6484,(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,(R Z3023 u60 60)⟩,⟨⟨(R u12 Z472 12),Z4811,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1347,Z5742,Z1347,Z1347⟩,⟨(R u12 Z2260 12),Z6769,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3382⟩,⟨⟨Z724,(R (R Z5145 u60 60) u124 124),Z724,Z724⟩,⟨(R u93 Z1493 93),Z6006,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2506 113),(R Z7056 u71 71),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4122,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1035,(R (R (R Z5416 u20 20) u60 60) u124 124),Z1035,Z1035⟩,⟨(R u103 (R u99 Z1810 99) 103),Z6270,(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨(R Z2781 u120 120),Z7685,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z292,(R (R Z4503 u60 60) u124 124),Z292,Z292⟩,⟨Z1210,Z5558,Z1210,Z1210⟩,⟨Z2151,Z6546,Z2151,Z2151⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u12 Z515 12),Z4849,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1380,Z5800,Z1380,Z1380⟩,⟨(R u45 Z2312 45),(R Z6825 u119 119),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3455⟩,⟨⟨(R u80 Z823 80),Z5186,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u29 Z1510 29),Z6048,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2528 49),(R (R Z7163 u71 71) u119 119),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4190 u20 20),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1096,Z5459,Z1096,Z1096⟩,⟨(R u99 Z1853 99),Z6382,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u64 Z2849 64),Z7834,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R Z326 u39 39),(R (R Z4698 u60 60) u124 124),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1241,Z5620,Z1241,Z1241⟩,⟨Z2179,Z6656,Z2179,Z2179⟩,(R (R (R Z3258 u111 111) u119 119) u128 128)⟩,⟨⟨(R u12 Z568 12),(R (R (R Z4898 u60 60) u120 120) u124 124),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1411,(R (R Z5854 u60 60) u124 124),Z1411,Z1411⟩,⟨(R u45 Z2338 45),Z6875,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3501⟩,⟨⟨(R Z906 u20 20),(R Z5254 u120 120),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1557 29),Z6094,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2576 49),Z7285,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3797⟩⟩,⟨⟨⟨Z186,(R Z4285 u20 20),Z186,Z186⟩,⟨Z1135,(R Z5504 u120 120),Z1135,Z1135⟩,⟨(R Z1945 u40 40),Z6438,(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R Z2970 u60 60)⟩,⟨⟨(R u104 (R u80 Z397 80) 104),Z4767,(R u104 (R u80 Z397 80) 104),(R u104 (R u80 Z397 80) 104)⟩,⟨Z1307,(R Z5689 u120 120),Z1307,Z1307⟩,⟨(R u99 Z2224 99),Z6721,(R u99 Z2224 99),(R u99 Z2224 99)⟩,Z3319⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z5098 u120 120),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1469 29),(R Z5958 u71 71),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2395 45),Z6971,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3564⟩,⟨⟨(R Z958 u20 20),(R (R Z5310 u60 60) u124 124),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u93 Z1595 93),(R (R Z6154 u71 71) u119 119),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2652 u20 20) u60 60),Z7502,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4006,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,(R (R (R Z5370 u20 20) u60 60) u124 124),Z1023,Z1023⟩,⟨Z1749,(R Z6218 u119 119),Z1749,Z1749⟩,⟨Z2754,Z7638,Z2754,Z2754⟩⟩,⟨⟨Z267,Z4403,Z267,Z267⟩,⟨Z1179,Z5542,Z1179,Z1179⟩,⟨(R u104 Z2074 104),Z6496,(R u104 Z2074 104),(R u104 Z2074 104)⟩,Z3042⟩,⟨⟨Z492,Z4817,Z492,Z492⟩,⟨Z1353,(R (R Z5751 u60 60) u124 124),Z1353,Z1353⟩,⟨(R Z2290 u76 76),Z6795,(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3393⟩,⟨⟨(R Z748 u16 16),Z5158,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1497 93),(R Z6014 u119 119),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2511 113),(R Z7100 u71 71),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4138,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1039,Z5424,Z1039,Z1039⟩,⟨Z1833,(R Z6278 u119 119),Z1833,Z1833⟩,⟨Z2785,Z7724,Z2785,Z2785⟩⟩,⟨⟨Z296,Z4546,Z296,Z296⟩,⟨Z1217,(R Z5573 u120 120),Z1217,Z1217⟩,⟨Z2157,(R Z6554 u119 119),Z2157,Z2157⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u12 Z522 12),Z4861,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1385,(R (R (R Z5811 u60 60) u120 120) u124 124),Z1385,Z1385⟩,⟨(R u109 Z2323 109),Z6832,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3462⟩,⟨⟨(R u80 Z827 80),(R (R Z5190 u60 60) u124 124),(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u93 Z1529 93),Z6055,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2532 49),Z7176,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4239 u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1111,(R Z5469 u120 120),Z1111,Z1111⟩,⟨(R u104 Z1857 104),Z6402,(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u64 Z2858 64)⟩,⟨⟨Z359,(R Z4714 u120 120),Z359,Z359⟩,⟨(R Z1251 u120 120),(R (R Z5635 u60 60) u124 124),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2184,Z6668,Z2184,Z2184⟩,(R u64 Z3266 64)⟩,⟨⟨(R u12 Z575 12),(R (R Z4902 u60 60) u124 124),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u12 Z1416 12),(R (R Z5861 u60 60) u124 124),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2358 109),(R Z6895 u71 71),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3527⟩,⟨⟨Z921,(R Z5281 u120 120),Z921,Z921⟩,⟨(R u29 Z1567 29),(R Z6114 u71 71),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2588 49),Z7336,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3811⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R (R Z4302 u20 20) u60 60) u124 124),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1143,Z5508,Z1143,Z1143⟩,⟨(R Z1950 u40 40),Z6452,(R Z1950 u40 40),(R Z1950 u40 40)⟩,Z2989⟩,⟨⟨(R u1 Z408 1),(R Z4785 u20 20),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1322,(R (R Z5699 u60 60) u124 124),Z1322,Z1322⟩,⟨(R u99 Z2235 99),Z6728,(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3333⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5106,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1474 29),Z5968,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u104 Z2472 104),Z6985,(R u104 Z2472 104),(R u104 Z2472 104)⟩,Z3575⟩,⟨⟨Z968,(R Z5318 u20 20),Z968,Z968⟩,⟨Z1637,Z6170,Z1637,Z1637⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7508 u119 119),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3880,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z980,(R Z5328 u20 20),Z980,Z980⟩,⟨(R u80 Z1649 80),Z6186,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2681,Z7559,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z207 1),Z4315,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1148,Z5522,Z1148,Z1148⟩,⟨Z1969,Z6470,Z1969,Z1969⟩,(R Z2996 u124 124)⟩,⟨⟨(R u65 Z447 65),Z4802,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1330,(R (R Z5706 u60 60) u124 124),Z1330,Z1330⟩,⟨(R u12 Z2246 12),Z6748,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3357⟩,⟨⟨(R Z694 u16 16),Z5114,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1486 93),Z5984,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2492 49),Z7017,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4034 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1028,(R (R Z5399 u20 20) u120 120),Z1028,Z1028⟩,⟨(R Z1762 u97 97),Z6244,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2768,Z7647,Z2768,Z2768⟩⟩,⟨⟨Z282,Z4418,Z282,Z282⟩,⟨(R (R Z1199 u71 71) u119 119),Z5550,(R (R Z1199 u71 71) u119 119),(R (R Z1199 u71 71) u119 119)⟩,⟨(R u109 Z2122 109),Z6516,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z3048 u124 124)⟩,⟨⟨(R Z507 u76 76),Z4824,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1358,(R (R Z5780 u60 60) u124 124),Z1358,Z1358⟩,⟨(R u45 Z2297 45),(R Z6814 u119 119),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3432⟩,⟨⟨(R u80 Z807 80),Z5173,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1502 29),Z6024,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2519 113),(R Z7132 u71 71),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4175 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1050 29),Z5434,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u99 Z1846 99),Z6350,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2805,Z7754,Z2805,Z2805⟩⟩,⟨⟨Z308,(R (R Z4610 u60 60) u124 124),Z308,Z308⟩,⟨Z1228,Z5580,Z1228,Z1228⟩,⟨Z2166,Z6632,Z2166,Z2166⟩,(R Z3206 u128 128)⟩,⟨⟨Z556,(R (R Z4873 u60 60) u124 124),Z556,Z556⟩,⟨Z1400,(R (R Z5840 u60 60) u124 124),Z1400,Z1400⟩,⟨(R u45 Z2331 45),Z6843,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3489⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5218 u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1534 93),Z6078,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2553 113),Z7227,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3763⟩⟩,⟨⟨⟨Z141,Z4250,Z141,Z141⟩,⟨Z1119,(R Z5490 u120 120),Z1119,Z1119⟩,⟨(R u104 Z1863 104),Z6424,(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R (R Z4726 u60 60) u124 124),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨(R u29 Z1260 29),(R (R (R Z5647 u60 60) u120 120) u124 124),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2189,Z6682,Z2189,Z2189⟩,(R u64 Z3274 64)⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z5074 u20 20),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1441,(R (R (R Z5869 u60 60) u120 120) u124 124),Z1441,Z1441⟩,⟨(R u109 Z2363 109),Z6910,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3538⟩,⟨⟨Z926,(R (R Z5300 u60 60) u124 124),Z926,Z926⟩,⟨(R u93 Z1582 93),(R Z6126 u71 71),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 (R u99 Z2615 99) 113),Z7357,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3935,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1016,(R Z5334 u20 20),Z1016,Z1016⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6194,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2731 u101 101) u119 119),Z7592,(R (R Z2731 u101 101) u119 119),(R (R Z2731 u101 101) u119 119)⟩⟩,⟨⟨Z247,Z4330,Z247,Z247⟩,⟨Z1158,(R (R Z5529 u60 60) u124 124),Z1158,Z1158⟩,⟨(R u104 (R u103 Z2060 103) 104),(R Z6478 u119 119),(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,Z3018⟩,⟨⟨Z465,Z4808,Z465,Z465⟩,⟨Z1343,(R (R Z5735 u60 60) u124 124),Z1343,Z1343⟩,⟨Z2253,Z6759,Z2253,Z2253⟩,Z3372⟩,⟨⟨(R u80 Z711 80),(R (R Z5135 u60 60) u124 124),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1490 93),Z5992,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2497 49),Z7024,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4042,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1032,(R (R (R (R Z5412 u20 20) u60 60) u120 120) u124 124),Z1032,Z1032⟩,⟨(R u99 Z1799 99),Z6252,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2778,(R Z7669 u119 119),Z2778,Z2778⟩⟩,⟨⟨Z289,(R (R Z4459 u60 60) u124 124),Z289,Z289⟩,⟨Z1204,(R Z5555 u120 120),Z1204,Z1204⟩,⟨Z2138,Z6528,Z2138,Z2138⟩,Z3105⟩,⟨⟨(R Z511 u76 76),(R Z4834 u120 120),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1368,Z5797,Z1368,Z1368⟩,⟨(R u45 Z2303 45),Z6822,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3451⟩,⟨⟨(R u80 Z817 80),(R Z5183 u120 120),(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u29 Z1507 29),Z6038,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2524 49),(R Z7155 u71 71),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4183,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1083 93),Z5442,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u104 (R u99 Z1850 99) 104),Z6362,(R u104 (R u99 Z1850 99) 104),(R u104 (R u99 Z1850 99) 104)⟩,⟨Z2844,Z7824,Z2844,Z2844⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4663 u60 60) u124 124),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1235,(R (R Z5595 u60 60) u124 124),Z1235,Z1235⟩,⟨Z2176,(R Z6640 u119 119),Z2176,Z2176⟩,Z3211⟩,⟨⟨(R Z562 u76 76),(R (R Z4891 u60 60) u124 124),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1408,(R (R Z5850 u60 60) u124 124),Z1408,Z1408⟩,⟨(R u45 Z2335 45),Z6869,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3496⟩,⟨⟨Z883,(R (R Z5244 u60 60) u124 124),Z883,Z883⟩,⟨(R u29 Z1554 29),(R Z6086 u119 119),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2557 113),Z7254,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3774⟩⟩,⟨⟨⟨Z173,(R Z4262 u20 20),Z173,Z173⟩,⟨Z1132,(R (R Z5500 u60 60) u124 124),Z1132,Z1132⟩,⟨Z1924,Z6432,Z1924,Z1924⟩,Z2956⟩,⟨⟨(R u104 (R u80 Z394 80) 104),Z4754,(R u104 (R u80 Z394 80) 104),(R u104 (R u80 Z394 80) 104)⟩,⟨(R u93 Z1292 93),(R (R Z5660 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u99 Z2217 99),(R Z6696 u119 119),(R u99 Z2217 99),(R u99 Z2217 99)⟩,(R u64 Z3284 64)⟩,⟨⟨Z618,Z5088,Z618,Z618⟩,⟨(R (R Z1462 u76 76) u124 124),Z5875,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2385 45),Z6927,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3546⟩,⟨⟨Z934,Z5306,Z934,Z934⟩,⟨(R u93 Z1592 93),(R Z6146 u71 71),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2649 u60 60),Z7390,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3990,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1020,(R Z5345 u20 20),Z1020,Z1020⟩,⟨Z1735,Z6212,Z1735,Z1735⟩,⟨Z2748,Z7625,Z2748,Z2748⟩⟩,⟨⟨Z261,(R (R Z4358 u60 60) u124 124),Z261,Z261⟩,⟨Z1170,(R Z5538 u120 120),Z1170,Z1170⟩,⟨(R u104 Z2067 104),Z6486,(R u104 Z2067 104),(R u104 Z2067 104)⟩,(R Z3024 u60 60)⟩,⟨⟨(R u12 Z475 12),Z4812,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1348,(R (R Z5744 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2269,Z6772,Z2269,Z2269⟩,Z3384⟩,⟨⟨(R Z745 u16 16),Z5150,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1494 93),Z6008,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2507 113),(R Z7057 u71 71),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4126 u20 20),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1036,Z5418,Z1036,Z1036⟩,⟨(R u99 (R Z1815 u97 97) 99),Z6272,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R Z2782 u120 120),Z7692,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z293,(R Z4538 u120 120),Z293,Z293⟩,⟨Z1211,Z5567,Z1211,Z1211⟩,⟨Z2152,Z6548,Z2152,Z2152⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u12 Z517 12),(R Z4855 u120 120),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨Z1381,(R (R Z5804 u60 60) u124 124),Z1381,Z1381⟩,⟨(R u109 Z2314 109),Z6826,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3456⟩,⟨⟨(R u80 (R Z824 u76 76) 80),(R (R (R Z5187 u60 60) u120 120) u124 124),(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,⟨Z1526,Z6050,Z1526,Z1526⟩,⟨(R u49 Z2529 49),(R Z7165 u71 71),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4194,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1101,(R Z5460 u120 120),Z1101,Z1101⟩,⟨(R u99 Z1854 99),Z6384,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u64 Z2851 64),Z7835,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z353,(R (R Z4699 u60 60) u124 124),Z353,Z353⟩,⟨Z1244,(R Z5621 u120 120),Z1244,Z1244⟩,⟨Z2180,(R Z6658 u119 119),Z2180,Z2180⟩,(R (R Z3259 u119 119) u128 128)⟩,⟨⟨(R u12 Z569 12),(R Z4899 u120 120),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1412,(R (R (R Z5857 u60 60) u120 120) u124 124),Z1412,Z1412⟩,⟨(R u45 Z2339 45),Z6876,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3503⟩,⟨⟨(R Z907 u20 20),(R (R Z5255 u60 60) u124 124),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1564 29),(R Z6102 u71 71),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2577 49),Z7308,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3799⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4293 u20 20),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1137,(R Z5505 u120 120),Z1137,Z1137⟩,⟨(R Z1946 u40 40),Z6440,(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R Z2972 u60 60)⟩,⟨⟨(R u104 Z398 104),Z4772,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨Z1309,Z5693,Z1309,Z1309⟩,⟨Z2225,Z6724,Z2225,Z2225⟩,Z3320⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z5099 u60 60) u124 124),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1470 29),(R Z5960 u71 71),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2398 45),Z6975,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3566⟩,⟨⟨(R Z959 u20 20),(R (R Z5311 u60 60) u124 124),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1606,(R (R Z6156 u71 71) u119 119),Z1606,Z1606⟩,⟨(R (R Z2653 u20 20) u60 60),Z7505,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z4009,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1024,(R (R (R Z5379 u20 20) u60 60) u124 124),Z1024,Z1024⟩,⟨Z1756,(R Z6220 u119 119),Z1756,Z1756⟩,⟨Z2756,Z7640,Z2756,Z2756⟩⟩,⟨⟨Z268,(R Z4406 u120 120),Z268,Z268⟩,⟨(R Z1195 u71 71),Z5544,(R Z1195 u71 71),(R Z1195 u71 71)⟩,⟨(R (R u104 Z2082 104) u120 120),Z6508,(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,Z3043⟩,⟨⟨Z502,Z4819,Z502,Z502⟩,⟨Z1354,Z5754,Z1354,Z1354⟩,⟨(R (R Z2291 u76 76) u124 124),Z6801,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,Z3395⟩,⟨⟨(R u80 Z756 80),(R Z5161 u120 120),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1498 93),(R Z6016 u119 119),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2512 113),(R Z7108 u71 71),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4150,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1040,Z5426,Z1040,Z1040⟩,⟨Z1834,(R Z6280 u119 119),Z1834,Z1834⟩,⟨(R Z2786 u120 120),Z7725,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z297,Z4550,Z297,Z297⟩,⟨Z1221,(R (R Z5574 u60 60) u124 124),Z1221,Z1221⟩,⟨Z2158,(R Z6556 u119 119),Z2158,Z2158⟩,Z3158⟩,⟨⟨Z524,(R (R Z4865 u60 60) u124 124),Z524,Z524⟩,⟨Z1391,(R Z5813 u120 120),Z1391,Z1391⟩,⟨(R u109 Z2324 109),Z6833,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3463⟩,⟨⟨(R u80 (R Z828 u76 76) 80),(R (R Z5191 u60 60) u124 124),(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u93 Z1530 93),Z6056,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2549 113),Z7177,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R (R Z4242 u60 60) u124 124),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1114,Z5474,Z1114,Z1114⟩,⟨Z1858,Z6404,Z1858,Z1858⟩,Z2893⟩,⟨⟨Z365,(R Z4718 u120 120),Z365,Z365⟩,⟨(R Z1252 u120 120),Z5636,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2185,(R Z6674 u119 119),Z2185,Z2185⟩,(R u64 Z3267 64)⟩,⟨⟨(R u12 Z579 12),Z4903,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u12 Z1419 12),(R (R (R Z5863 u60 60) u120 120) u124 124),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2359 109),Z6901,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3528⟩,⟨⟨Z922,(R (R Z5282 u60 60) u124 124),Z922,Z922⟩,⟨(R u29 Z1568 29),(R Z6118 u71 71),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2590 49),Z7346,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3813⟩⟩,⟨⟨⟨(R Z192 u76 76),(R Z4306 u20 20),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1144,Z5512,Z1144,Z1144⟩,⟨(R u104 Z1961 104),Z6454,(R u104 Z1961 104),(R u104 Z1961 104)⟩,Z2990⟩,⟨⟨Z429,(R Z4789 u20 20),Z429,Z429⟩,⟨Z1323,Z5700,Z1323,Z1323⟩,⟨(R Z2238 u111 111),(R Z6736 u71 71),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3337⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5108,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1477 29),Z5974,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u104 (R u80 Z2476 80) 104),Z6987,(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩,Z3578⟩,⟨⟨Z969,(R Z5320 u20 20),Z969,Z969⟩,⟨(R u80 Z1638 80),Z6172,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2677 u120 120),Z7509,(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z985,(R Z5330 u20 20),Z985,Z985⟩,⟨(R Z1654 u128 128),Z6188,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2682 49),Z7568,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z218,Z4318,Z218,Z218⟩,⟨Z1149,Z5526,Z1149,Z1149⟩,⟨(R Z1975 u101 101),Z6472,(R Z1975 u101 101),(R Z1975 u101 101)⟩,Z2997⟩,⟨⟨Z455,Z4803,Z455,Z455⟩,⟨Z1335,(R (R Z5714 u60 60) u124 124),Z1335,Z1335⟩,⟨Z2247,Z6752,Z2247,Z2247⟩,Z3359⟩,⟨⟨(R Z695 u16 16),Z5120,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1487 93),Z5986,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2493 49),Z7019,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4035 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1029,(R (R (R Z5400 u20 20) u60 60) u124 124),Z1029,Z1029⟩,⟨(R Z1763 u97 97),Z6246,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2769,(R Z7648 u119 119),Z2769,Z2769⟩⟩,⟨⟨Z283,Z4442,Z283,Z283⟩,⟨(R (R Z1200 u71 71) u119 119),Z5552,(R (R Z1200 u71 71) u119 119),(R (R Z1200 u71 71) u119 119)⟩,⟨(R u109 Z2128 109),(R Z6518 u119 119),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R Z3049 u124 124)⟩,⟨⟨(R Z508 u76 76),Z4825,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1359,(R (R (R Z5783 u60 60) u120 120) u124 124),Z1359,Z1359⟩,⟨(R u45 Z2298 45),Z6815,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3433⟩,⟨⟨(R u80 Z811 80),(R (R Z5175 u60 60) u124 124),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u29 Z1503 29),(R Z6030 u71 71),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z7134 u71 71),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4178 u60 60) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1070 93),Z5436,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u99 Z1847 99),Z6354,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R Z2810 u39 39),Z7761,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z314,(R (R Z4611 u60 60) u124 124),Z314,Z314⟩,⟨Z1229,(R (R (R Z5581 u60 60) u120 120) u124 124),Z1229,Z1229⟩,⟨Z2170,Z6634,Z2170,Z2170⟩,(R Z3207 u128 128)⟩,⟨⟨(R Z559 u76 76),Z4874,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1401,(R (R Z5844 u60 60) u124 124),Z1401,Z1401⟩,⟨(R u45 Z2332 45),Z6845,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3491⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5219 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1535 93),Z6080,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2554 113),Z7231,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u12 Z150 12),(R Z4254 u20 20),(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1121,Z5492,Z1121,Z1121⟩,⟨Z1864,Z6426,Z1864,Z1864⟩,(R u113 Z2933 113)⟩,⟨⟨(R u80 Z390 80),(R (R Z4727 u60 60) u124 124),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u29 Z1261 29),(R Z5648 u120 120),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2199,Z6684,Z2199,Z2199⟩,(R u64 Z3278 64)⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z5081 u20 20),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1444,(R (R (R Z5870 u60 60) u120 120) u124 124),Z1444,Z1444⟩,⟨(R u109 Z2364 109),Z6920,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3540⟩,⟨⟨Z931,Z5302,Z931,Z931⟩,⟨(R u93 Z1583 93),(R Z6128 u71 71),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2616 113),Z7377,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3979,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1017,(R Z5335 u20 20),Z1017,Z1017⟩,⟨Z1712,Z6206,Z1712,Z1712⟩,⟨Z2734,(R Z7614 u119 119),Z2734,Z2734⟩⟩,⟨⟨Z250,Z4334,Z250,Z250⟩,⟨Z1160,Z5531,Z1160,Z1160⟩,⟨(R u104 (R u103 Z2061 103) 104),(R Z6480 u119 119),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,(R Z3020 u60 60)⟩,⟨⟨Z466,(R Z4809 u120 120),Z466,Z466⟩,⟨Z1345,(R Z5739 u120 120),Z1345,Z1345⟩,⟨(R u12 Z2255 12),Z6767,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3373⟩,⟨⟨Z715,Z5139,Z715,Z715⟩,⟨(R u93 Z1491 93),Z6002,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2499 49),(R Z7027 u119 119),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4043,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1033,(R (R Z5413 u20 20) u120 120),Z1033,Z1033⟩,⟨(R u103 (R u99 Z1808 99) 103),Z6254,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨Z2779,Z7673,Z2779,Z2779⟩⟩,⟨⟨Z290,Z4462,Z290,Z290⟩,⟨Z1205,(R (R Z5556 u60 60) u124 124),Z1205,Z1205⟩,⟨Z2144,Z6542,Z2144,Z2144⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z512,(R (R Z4835 u60 60) u124 124),Z512,Z512⟩,⟨Z1369,(R Z5798 u120 120),Z1369,Z1369⟩,⟨(R u45 Z2304 45),Z6823,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3452⟩,⟨⟨(R u80 Z818 80),(R (R Z5184 u60 60) u124 124),(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u29 Z1508 29),Z6040,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2525 49),(R Z7158 u71 71),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4186,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1091,(R (R Z5451 u60 60) u124 124),Z1091,Z1091⟩,⟨(R u104 (R u99 Z1851 99) 104),Z6374,(R u104 (R u99 Z1851 99) 104),(R u104 (R u99 Z1851 99) 104)⟩,⟨(R u64 Z2845 64),Z7825,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R Z324 u39 39),(R (R Z4682 u60 60) u124 124),(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1238,(R (R Z5605 u60 60) u124 124),Z1238,Z1238⟩,⟨Z2177,Z6648,Z2177,Z2177⟩,(R u64 Z3216 64)⟩,⟨⟨(R Z563 u76 76),(R Z4894 u120 120),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1409,(R (R Z5851 u60 60) u124 124),Z1409,Z1409⟩,⟨(R u45 Z2336 45),(R Z6870 u119 119),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3498⟩,⟨⟨Z900,Z5247,Z900,Z900⟩,⟨(R u29 Z1555 29),(R Z6088 u119 119),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2558 113),Z7275,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3793⟩⟩,⟨⟨⟨Z179,(R Z4274 u20 20),Z179,Z179⟩,⟨Z1133,Z5502,Z1133,Z1133⟩,⟨Z1931,(R Z6434 u119 119),Z1931,Z1931⟩,Z2965⟩,⟨⟨(R u104 Z395 104),Z4758,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R u93 Z1293 93),(R (R Z5669 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2218,Z6715,Z2218,Z2218⟩,Z3317⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5091,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1464 u76 76) u124 124),Z5902,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u45 Z2386 45),Z6947,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3547⟩,⟨⟨Z936,(R (R (R Z5307 u60 60) u120 120) u124 124),Z936,Z936⟩,⟨(R u93 Z1593 93),(R Z6148 u71 71),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2650 u20 20) u60 60),Z7489,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,Z3852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3993,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1021,(R Z5347 u20 20),Z1021,Z1021⟩,⟨Z1736,Z6214,Z1736,Z1736⟩,⟨Z2749,Z7633,Z2749,Z2749⟩⟩,⟨⟨Z262,Z4362,Z262,Z262⟩,⟨Z1172,(R (R Z5539 u60 60) u124 124),Z1172,Z1172⟩,⟨(R u104 Z2069 104),Z6488,(R u104 Z2069 104),(R u104 Z2069 104)⟩,Z3037⟩,⟨⟨Z478,Z4815,Z478,Z478⟩,⟨Z1349,(R (R (R Z5747 u60 60) u120 120) u124 124),Z1349,Z1349⟩,⟨Z2270,Z6773,Z2270,Z2270⟩,Z3385⟩,⟨⟨(R Z746 u16 16),(R Z5153 u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1495 93),Z6010,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2508 113),(R Z7061 u71 71),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4130,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1037,Z5420,Z1037,Z1037⟩,⟨Z1818,Z6274,Z1818,Z1818⟩,⟨(R Z2783 u120 120),Z7712,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z294,(R (R Z4542 u60 60) u124 124),Z294,Z294⟩,⟨Z1215,(R (R Z5569 u60 60) u124 124),Z1215,Z1215⟩,⟨Z2153,Z6550,Z2153,Z2153⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u12 Z518 12),(R (R Z4856 u60 60) u124 124),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1383,(R (R Z5808 u60 60) u124 124),Z1383,Z1383⟩,⟨(R u109 Z2316 109),Z6827,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3458⟩,⟨⟨(R u80 (R Z825 u76 76) 80),(R Z5188 u120 120),(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨(R u93 Z1527 93),Z6052,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2530 49),(R (R Z7167 u71 71) u119 119),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4214,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1107,(R (R Z5461 u60 60) u124 124),Z1107,Z1107⟩,⟨(R u104 Z1855 104),(R Z6386 u119 119),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2853,(R Z7844 u119 119),Z2853,Z2853⟩⟩,⟨⟨Z354,(R (R (R Z4710 u60 60) u120 120) u124 124),Z354,Z354⟩,⟨Z1248,(R (R Z5622 u60 60) u124 124),Z1248,Z1248⟩,⟨Z2182,(R Z6660 u119 119),Z2182,Z2182⟩,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨(R u12 Z573 12),(R Z4900 u120 120),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1413,(R Z5859 u120 120),Z1413,Z1413⟩,⟨(R u109 Z2356 109),(R Z6891 u71 71),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3505⟩,⟨⟨Z908,(R (R Z5265 u60 60) u124 124),Z908,Z908⟩,⟨(R u29 Z1565 29),(R Z6106 u71 71),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2579 49),Z7313,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3800⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4295 u20 20),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1140,(R (R Z5506 u60 60) u124 124),Z1140,Z1140⟩,⟨(R Z1947 u40 40),Z6444,(R Z1947 u40 40),(R Z1947 u40 40)⟩,Z2978⟩,⟨⟨(R u104 (R u80 Z399 80) 104),(R (R Z4781 u60 60) u124 124),(R u104 (R u80 Z399 80) 104),(R u104 (R u80 Z399 80) 104)⟩,⟨Z1315,(R (R Z5695 u60 60) u124 124),Z1315,Z1315⟩,⟨(R u99 Z2229 99),Z6725,(R u99 Z2229 99),(R u99 Z2229 99)⟩,Z3325⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5101,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1472 29),Z5962,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2435,Z6977,Z2435,Z2435⟩,Z3572⟩,⟨⟨(R Z960 u20 20),(R Z5313 u20 20),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u64 Z1624 64),(R Z6158 u71 71),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R (R Z2654 u20 20) u60 60),Z7506,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨Z35,Z4010,Z35,Z35⟩,⟨Z1025,(R Z5385 u20 20),Z1025,Z1025⟩,⟨(R Z1759 u97 97),Z6222,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2757,Z7641,Z2757,Z2757⟩⟩,⟨⟨Z269,(R (R Z4410 u60 60) u124 124),Z269,Z269⟩,⟨(R Z1196 u119 119),(R Z5547 u120 120),(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨(R u45 Z2084 45),Z6510,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3044⟩,⟨⟨Z503,Z4821,Z503,Z503⟩,⟨Z1355,(R Z5757 u120 120),Z1355,Z1355⟩,⟨(R (R Z2292 u76 76) u124 124),Z6803,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,Z3399⟩,⟨⟨(R (R Z776 u71 71) u111 111),(R (R Z5162 u60 60) u124 124),(R (R Z776 u71 71) u111 111),(R (R Z776 u71 71) u111 111)⟩,⟨(R u93 Z1499 93),Z6018,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2514 113),(R Z7111 u71 71),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4155,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1041,(R Z5427 u120 120),Z1041,Z1041⟩,⟨Z1838,Z6282,Z1838,Z1838⟩,⟨Z2789,Z7748,Z2789,Z2789⟩⟩,⟨⟨Z298,(R (R Z4578 u60 60) u124 124),Z298,Z298⟩,⟨(R Z1223 u20 20),(R Z5577 u120 120),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2159,Z6560,Z2159,Z2159⟩,(R u64 Z3169 64)⟩,⟨⟨Z531,Z4869,Z531,Z531⟩,⟨Z1394,(R (R Z5814 u60 60) u124 124),Z1394,Z1394⟩,⟨(R (R u109 (R Z2328 u101 101) 109) u111 111),Z6834,(R (R u109 (R Z2328 u101 101) 109) u111 111),(R (R u109 (R Z2328 u101 101) 109) u111 111)⟩,Z3464⟩,⟨⟨(R u80 (R Z829 u76 76) 80),(R Z5193 u20 20),(R u80 (R Z829 u76 76) 80),(R u80 (R Z829 u76 76) 80)⟩,⟨(R u93 Z1531 93),Z6058,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2550 113),Z7181,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4243 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1116,(R (R Z5478 u60 60) u124 124),Z1116,Z1116⟩,⟨Z1859,Z6408,Z1859,Z1859⟩,(R u49 Z2895 49)⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z4719 u120 120),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R Z1253 u120 120),(R Z5643 u120 120),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2186,(R Z6676 u119 119),Z2186,Z2186⟩,(R u64 Z3268 64)⟩,⟨⟨(R u12 Z580 12),(R Z5069 u120 120),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u12 Z1425 12),(R Z5865 u120 120),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2360 109),Z6903,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3531⟩,⟨⟨Z923,Z5283,Z923,Z923⟩,⟨(R u29 Z1569 29),(R Z6120 u71 71),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2603 113),Z7347,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3816⟩⟩,⟨⟨⟨(R Z193 u76 76),(R Z4310 u20 20),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1145,Z5516,Z1145,Z1145⟩,⟨(R u104 Z1962 104),Z6456,(R u104 Z1962 104),(R u104 Z1962 104)⟩,Z2991⟩,⟨⟨(R u65 Z434 65),(R Z4792 u20 20),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1327,Z5701,Z1327,Z1327⟩,⟨Z2242,(R Z6741 u71 71),Z2242,Z2242⟩,Z3351⟩,⟨⟨Z671,(R Z5111 u120 120),Z671,Z671⟩,⟨(R u29 Z1483 29),Z5978,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u104 (R u80 Z2479 80) 104),Z6994,(R u104 (R u80 Z2479 80) 104),(R u104 (R u80 Z2479 80) 104)⟩,Z3585⟩,⟨⟨Z971,(R Z5322 u20 20),Z971,Z971⟩,⟨(R u80 Z1640 80),Z6178,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2678 u124 124),Z7512,(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3882,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z986,(R Z5331 u20 20),Z986,Z986⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6190,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2705,Z7571,Z2705,Z2705⟩⟩,⟨⟨(R u65 Z226 65),Z4319,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1154,Z5527,Z1154,Z1154⟩,⟨(R u104 (R u103 Z2057 103) 104),Z6474,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,(R Z2998 u124 124)⟩,⟨⟨Z459,Z4804,Z459,Z459⟩,⟨Z1336,Z5720,Z1336,Z1336⟩,⟨(R u12 Z2249 12),Z6753,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3361⟩,⟨⟨(R u80 Z708 80),(R Z5123 u120 120),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1488 93),Z5988,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2495 49),Z7022,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4038 u60 60) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1030,(R (R Z5408 u20 20) u120 120),Z1030,Z1030⟩,⟨(R u103 (R u99 Z1796 99) 103),Z6248,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨Z2770,Z7667,Z2770,Z2770⟩⟩,⟨⟨Z287,(R Z4454 u120 120),Z287,Z287⟩,⟨Z1201,Z5553,Z1201,Z1201⟩,⟨(R Z2133 u97 97),(R Z6520 u119 119),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R Z3050 u124 124)⟩,⟨⟨(R Z509 u76 76),Z4828,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1360,(R (R Z5786 u60 60) u124 124),Z1360,Z1360⟩,⟨(R u45 Z2299 45),Z6818,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3434⟩,⟨⟨(R u80 Z812 80),Z5176,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u29 Z1505 29),Z6034,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2522,(R Z7153 u71 71),Z2522,Z2522⟩,Z3679⟩⟩,⟨⟨⟨Z87,(R (R Z4179 u60 60) u124 124),Z87,Z87⟩,⟨(R u93 Z1076 93),(R Z5439 u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u99 Z1848 99),Z6356,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2841,Z7818,Z2841,Z2841⟩⟩,⟨⟨Z317,Z4615,Z317,Z317⟩,⟨Z1230,(R (R Z5584 u60 60) u124 124),Z1230,Z1230⟩,⟨Z2171,Z6636,Z2171,Z2171⟩,(R Z3208 u128 128)⟩,⟨⟨(R Z560 u76 76),Z4875,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1404,Z5846,Z1404,Z1404⟩,⟨(R u45 Z2333 45),Z6864,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3493⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5220,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1536 93),Z6082,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2555 113),Z7233,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4255 u20 20),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1122,(R (R Z5496 u60 60) u124 124),Z1122,Z1122⟩,⟨(R u45 Z1879 45),Z6428,(R u45 Z1879 45),(R u45 Z1879 45)⟩,Z2946⟩,⟨⟨(R u104 Z392 104),Z4730,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u29 Z1267 29),(R (R Z5650 u60 60) u124 124),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2211 u35 35),(R Z6690 u119 119),(R Z2211 u35 35),(R Z2211 u35 35)⟩,(R u64 Z3279 64)⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z5083 u20 20),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1450,(R Z5871 u120 120),Z1450,Z1450⟩,⟨(R u109 Z2365 109),Z6922,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3542⟩,⟨⟨Z932,(R Z5303 u120 120),Z932,Z932⟩,⟨(R u93 Z1590 93),(R Z6130 u71 71),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 (R u99 Z2617 99) 113),Z7381,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3983,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1018,(R (R Z5336 u20 20) u120 120),Z1018,Z1018⟩,⟨Z1723,Z6208,Z1723,Z1723⟩,⟨Z2742,Z7618,Z2742,Z2742⟩⟩,⟨⟨Z255,Z4350,Z255,Z255⟩,⟨Z1167,Z5536,Z1167,Z1167⟩,⟨(R u104 (R u103 Z2063 103) 104),Z6482,(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,(R Z3022 u60 60)⟩,⟨⟨(R u12 Z471 12),(R (R Z4810 u60 60) u124 124),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1346,(R (R Z5740 u60 60) u124 124),Z1346,Z1346⟩,⟨(R u12 Z2257 12),Z6768,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3375⟩,⟨⟨Z722,Z5143,Z722,Z722⟩,⟨(R u93 Z1492 93),Z6004,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2505 49),Z7029,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4047,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1034,(R (R (R Z5415 u20 20) u60 60) u124 124),Z1034,Z1034⟩,⟨(R u103 (R u99 Z1809 99) 103),Z6256,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨Z2780,Z7680,Z2780,Z2780⟩⟩,⟨⟨Z291,(R (R Z4502 u60 60) u124 124),Z291,Z291⟩,⟨Z1209,Z5557,Z1209,Z1209⟩,⟨Z2150,Z6544,Z2150,Z2150⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u12 Z513 12),(R (R Z4846 u60 60) u124 124),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1370,(R (R Z5799 u60 60) u124 124),Z1370,Z1370⟩,⟨(R u45 Z2306 45),Z6824,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3454⟩,⟨⟨(R u80 Z819 80),Z5185,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1509 29),Z6046,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2526 49),(R (R Z7159 u71 71) u119 119),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4187,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1095,Z5455,Z1095,Z1095⟩,⟨(R u99 Z1852 99),Z6378,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2847,(R Z7833 u119 119),Z2847,Z2847⟩⟩,⟨⟨(R Z325 u39 39),(R (R Z4683 u60 60) u124 124),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1239,(R (R Z5614 u60 60) u124 124),Z1239,Z1239⟩,⟨Z2178,Z6654,Z2178,Z2178⟩,Z3237⟩,⟨⟨(R u12 Z567 12),(R (R Z4895 u60 60) u124 124),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1410,(R Z5853 u120 120),Z1410,Z1410⟩,⟨(R u45 Z2337 45),(R Z6874 u119 119),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3500⟩,⟨⟨Z901,Z5253,Z901,Z901⟩,⟨(R u29 Z1556 29),Z6090,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2575,Z7278,Z2575,Z2575⟩,Z3794⟩⟩,⟨⟨⟨Z183,(R Z4278 u20 20),Z183,Z183⟩,⟨Z1134,(R (R (R Z5503 u60 60) u120 120) u124 124),Z1134,Z1134⟩,⟨Z1943,(R Z6436 u119 119),Z1943,Z1943⟩,(R Z2968 u60 60)⟩,⟨⟨(R u80 Z396 80),(R (R Z4765 u60 60) u124 124),(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1304,(R (R Z5677 u60 60) u124 124),Z1304,Z1304⟩,⟨(R u99 Z2223 99),Z6720,(R u99 Z2223 99),(R u99 Z2223 99)⟩,Z3318⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5093,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1468 29),Z5954,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2394 45),Z6956,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3563⟩,⟨⟨(R Z957 u20 20),(R Z5308 u120 120),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1594 93),(R Z6150 u71 71),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2651 u20 20),Z7501,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3994,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1022,(R (R (R Z5349 u20 20) u60 60) u124 124),Z1022,Z1022⟩,⟨Z1737,Z6216,Z1737,Z1737⟩,⟨Z2750,Z7636,Z2750,Z2750⟩⟩,⟨⟨Z263,Z4401,Z263,Z263⟩,⟨Z1175,Z5541,Z1175,Z1175⟩,⟨(R u104 Z2071 104),Z6494,(R u104 Z2071 104),(R u104 Z2071 104)⟩,Z3038⟩,⟨⟨Z491,Z4816,Z491,Z491⟩,⟨Z1350,(R (R Z5750 u60 60) u124 124),Z1350,Z1350⟩,⟨Z2273,Z6794,Z2273,Z2273⟩,Z3392⟩,⟨⟨(R Z747 u16 16),(R (R Z5154 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1496 93),Z6012,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2510 113),(R Z7083 u71 71),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4134,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1038,Z5422,Z1038,Z1038⟩,⟨Z1832,Z6276,Z1832,Z1832⟩,⟨(R Z2784 u120 120),Z7713,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z295,(R (R Z4543 u60 60) u124 124),Z295,Z295⟩,⟨Z1216,Z5572,Z1216,Z1216⟩,⟨Z2156,Z6552,Z2156,Z2156⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u12 Z519 12),Z4859,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1384,Z5810,Z1384,Z1384⟩,⟨(R u109 Z2317 109),Z6829,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3460⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z5189 u120 120),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1528 93),Z6054,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2531 49),(R Z7170 u71 71),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4238 u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1108,Z5466,Z1108,Z1108⟩,⟨(R u104 Z1856 104),Z6390,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u64 Z2855 64),Z7846,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z356,(R (R (R Z4711 u60 60) u120 120) u124 124),Z356,Z356⟩,⟨(R Z1250 u120 120),Z5623,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2183,Z6664,Z2183,Z2183⟩,(R (R (R Z3261 u111 111) u119 119) u128 128)⟩,⟨⟨(R u12 Z574 12),(R (R Z4901 u60 60) u124 124),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1414,(R (R Z5860 u60 60) u124 124),Z1414,Z1414⟩,⟨(R u109 Z2357 109),(R Z6894 u71 71),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3506⟩,⟨⟨Z920,(R (R Z5274 u60 60) u124 124),Z920,Z920⟩,⟨(R u29 Z1566 29),(R Z6108 u71 71),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2586 49),Z7332,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3808⟩⟩,⟨⟨⟨Z190,(R (R Z4298 u20 20) u120 120),Z190,Z190⟩,⟨Z1142,(R (R Z5507 u60 60) u124 124),Z1142,Z1142⟩,⟨(R Z1948 u40 40),Z6450,(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z2979⟩,⟨⟨Z406,(R Z4784 u20 20),Z406,Z406⟩,⟨Z1321,(R Z5698 u120 120),Z1321,Z1321⟩,⟨(R u99 Z2230 99),(R Z6727 u119 119),(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3328⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5105,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1473 29),Z5966,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6979,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3574⟩,⟨⟨Z967,(R Z5314 u20 20),Z967,Z967⟩,⟨(R Z1627 u16 16),(R Z6160 u71 71),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2670,Z7507,Z2670,Z2670⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4011,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1026,(R (R Z5386 u20 20) u120 120),Z1026,Z1026⟩,⟨(R Z1760 u97 97),Z6228,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2758,Z7645,Z2758,Z2758⟩⟩,⟨⟨Z270,(R (R Z4411 u60 60) u124 124),Z270,Z270⟩,⟨(R (R Z1197 u71 71) u119 119),(R (R Z5548 u60 60) u124 124),(R (R Z1197 u71 71) u119 119),(R (R Z1197 u71 71) u119 119)⟩,⟨(R u109 Z2110 109),Z6512,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z3046 u124 124)⟩,⟨⟨Z504,(R Z4822 u120 120),Z504,Z504⟩,⟨Z1356,(R (R Z5758 u60 60) u124 124),Z1356,Z1356⟩,⟨(R (R Z2293 u76 76) u124 124),Z6806,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,Z3401⟩,⟨⟨(R u80 Z805 80),Z5163,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1500,Z6020,Z1500,Z1500⟩,⟨(R u113 Z2515 113),(R Z7115 u71 71),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4162,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1042,(R (R Z5428 u60 60) u124 124),Z1042,Z1042⟩,⟨(R (R Z1841 u35 35) u40 40),Z6284,(R (R Z1841 u35 35) u40 40),(R (R Z1841 u35 35) u40 40)⟩,⟨Z2796,Z7749,Z2796,Z2796⟩⟩,⟨⟨Z299,(R (R Z4579 u60 60) u124 124),Z299,Z299⟩,⟨(R Z1224 u20 20),(R (R Z5578 u60 60) u124 124),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2160,Z6564,Z2160,Z2160⟩,Z3183⟩,⟨⟨Z551,Z4871,Z551,Z551⟩,⟨Z1395,(R (R Z5815 u60 60) u124 124),Z1395,Z1395⟩,⟨Z2329,Z6836,Z2329,Z2329⟩,Z3465⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5194 u20 20),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1532 93),Z6062,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2551 113),Z7203,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z4246,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1117,Z5479,Z1117,Z1117⟩,⟨(R u104 Z1861 104),Z6410,(R u104 Z1861 104),(R u104 Z1861 104)⟩,(R u113 Z2921 113)⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R (R Z4722 u60 60) u124 124),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1254,(R (R Z5644 u60 60) u124 124),Z1254,Z1254⟩,⟨Z2187,Z6678,Z2187,Z2187⟩,(R u64 Z3272 64)⟩,⟨⟨(R u12 Z581 12),(R (R Z5070 u60 60) u124 124),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R (R Z1435 u20 20) u60 60),(R (R Z5866 u60 60) u124 124),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u109 Z2361 109),Z6905,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3533⟩,⟨⟨Z924,(R (R Z5295 u60 60) u124 124),Z924,Z924⟩,⟨(R u93 Z1580 93),(R Z6122 u71 71),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z7351,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,Z3818⟩⟩,⟨⟨⟨Z194,Z4313,Z194,Z194⟩,⟨Z1146,(R Z5517 u120 120),Z1146,Z1146⟩,⟨(R u104 Z1963 104),Z6466,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R Z2994 u124 124)⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4796 u20 20) u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1328,(R (R (R Z5702 u60 60) u120 120) u124 124),Z1328,Z1328⟩,⟨Z2243,(R Z6743 u71 71),Z2243,Z2243⟩,Z3352⟩,⟨⟨(R Z692 u16 16),(R (R Z5112 u60 60) u124 124),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1484 93),Z5980,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2490 49),Z6995,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3589⟩,⟨⟨Z972,(R (R Z5323 u20 20) u120 120),Z972,Z972⟩,⟨(R u80 Z1644 80),Z6182,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R (R Z2679 u120 120) u124 124),Z7515,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩,Z3878⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22789 ok22789)
