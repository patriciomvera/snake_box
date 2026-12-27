import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s14481 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1130537660042870852) (lf 57349) (lf 57349)) (lf 1107989974287310998) (lf 139104664461525) (lf 10604118046)) (node (node (lf 1006739467) (lf 108864805060676) (lf 1006739467) (lf 1006739467)) (lf 1630403) (lf 3473693) (lf 954848888547246108)) (node (lf 10537312397) (lf 118211594469526) (lf 3424633) (lf 1044920334828765192)) (node (lf 15772016811) (lf 7986798631) (lf 864785697394393132) (lf 16845537300))) (node (node (node (lf 1409359877) (lf 16845946950) (lf 1409359877) (lf 1409359877)) (lf 1007677) (lf 1144050111280234678) (lf 11543707692)) (node (lf 94568470126730) (lf 15503777927) (lf 3178801) (lf 7822203208151649861676)) (node (lf 1351717) (lf 8389369933) (lf 1335312) (lf 738675560435449868)) (node (lf 61026049777679) (lf 15638249700) (lf 139646433034307) (lf 882795697320525860))) (node (node (node (lf 13221798021) (lf 16846225512) (lf 13221798021) (lf 13221798021)) (lf 4094074925) (lf 2072827) (lf 12080513076)) (node (lf 10134659219) (lf 59928551661581) (lf 3260743) (lf 954862082686779444)) (node (lf 88859811120682653817520134) (lf 1892547) (lf 10940039198) (lf 1130484879860072462)) (node (lf 7583834157) (lf 68726792233005) (lf 622608) (lf 16845045798))) (node (node (node (lf 10134610055) (lf 8560181037701221892104) (lf 10134610055) (lf 10134610055)) (lf 12953575607) (lf 3227907) (lf 917576)) (node (lf 1237015) (lf 64327403610181) (lf 3342691) (lf 1130480481410842632)) (node (lf 57727112224777) (lf 15638241477) (lf 917571) (lf 1071941932995690510)) (node (lf 64324987297813) (lf 7584211053) (lf 116555749425168) (lf 1130531062167699512)))) (node (node (node (node (lf 1138821) (lf 108862053744710) (lf 1138821) (lf 1138821)) (lf 66524279136309) (lf 1135041812513980596) (lf 11274879016)) (node (node (lf 24740957921293) (lf 13288276038) (lf 24740957921293) (lf 24740957921293)) (lf 46734412161093) (lf 3408159) (lf 7822194198753371848744)) (node (lf 10551960982613777399822) (lf 66526426865737) (lf 3375485) (lf 1071941932593037320)) (node (lf 7315234829) (lf 15638257863) (lf 107213927350316) (lf 882790749182656534))) (node (node (node (lf 4630618117) (lf 138004547862616) (lf 4630618117) (lf 4630618117)) (lf 1564827) (lf 66528440393817) (lf 100067235512366)) (node (lf 25840603766799) (lf 40136939708425) (lf 3391803) (lf 954857684640268332)) (node (lf 95119098552453) (lf 6376054815) (lf 92369915805712) (lf 891797947766325260)) (node (lf 1071961176664260750) (lf 15638249640) (lf 138546787582019) (lf 1044925283906158628))) (node (node (node (lf 1543577607) (lf 16846258284) (lf 1543577607) (lf 1543577607)) (lf 8389107757) (lf 14020088513050675347548) (lf 117659958689846)) (node (lf 99516339626131) (lf 12249124504285601153036) (lf 3375437) (lf 1144014369366540342)) (node (lf 31338833174565) (lf 8929278100447367282850) (lf 11677319203) (lf 85221680922638)) (node (lf 7583637521) (lf 138554371817700) (lf 16912449552) (lf 138004547862566))) (node (node (node (lf 1122313) (lf 127552744914956) (lf 1122313) (lf 1122313)) (lf 12819292335) (lf 3547567) (lf 16912449612)) (node (lf 819742003734659206) (lf 134704470204565) (lf 3309929) (lf 698140414741495816)) (node (lf 57728185999369) (lf 15906676901) (lf 878297595318222876) (lf 16845488142)) (node (lf 134702322458773) (lf 16577896691) (lf 95667980976156) (lf 1130538758749208632)))) (node (node (node (node (lf 1204359) (lf 1062958374113345606) (lf 1204359) (lf 1204359)) (lf 66524816023605) (lf 1135041811574325428) (lf 11275206696)) (node (lf 42334217805837) (lf 97926681115941660810297348) (lf 3227941) (lf 7822230227550390878248)) (node (lf 1581215) (lf 1728715) (lf 3506557) (lf 1107970729612066824)) (node (lf 129753983303844) (lf 1908841) (lf 107214061568046) (lf 1130531059885998102))) (node (node (node (lf 10000343173) (lf 2056280) (lf 10000343173) (lf 10000343173)) (lf 2056371) (lf 66528306077785) (lf 117659421818926)) (node (lf 11745222791) (lf 57730333745221) (lf 3522881) (lf 1135001672419475500)) (node (lf 8412526040113757855906) (lf 106994141370981130044981282) (lf 105557613084688) (lf 1130531059214909452)) (node (lf 7583686701) (lf 16040960235) (lf 10603446288) (lf 11007123492))) (node (node (node (lf 2617368583) (lf 16846274670) (lf 2617368583) (lf 2617368583)) (lf 4362592287) (lf 16980590828) (lf 12885524544)) (node (lf 117110136348821) (lf 1630351) (lf 3490125) (lf 9372081002112122585152)) (node (lf 7046766631) (lf 7047258181) (lf 12215148598) (lf 882790748645785614)) (node (lf 3691421747) (lf 1957999) (lf 954855485616750608) (lf 138005219033126))) (node (node (node (lf 9740205152083120300038) (lf 134150351650836) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1581121) (lf 3293449) (lf 14362214486)) (node (lf 253979) (lf 1098995421161226388) (lf 3309933) (lf 828747552714588168)) (node (lf 128105521160329) (lf 1892455) (lf 86866250981406) (lf 882790749048438804)) (node (lf 31339772698647) (lf 2007157) (lf 10469900316) (lf 107762542116932)))) (node (node (node (node (lf 1335435) (lf 1098987171132375110) (lf 1335435) (lf 1335435)) (lf 106115288703145) (lf 69826975031351) (lf 11543314476)) (node (lf 95118293049477) (lf 1630279) (lf 3227943) (lf 92366493515816)) (node (lf 319523) (lf 1663131) (lf 3408255) (lf 698136016963354636)) (node (lf 3154468903) (lf 108807456308923179341512744) (lf 105564055928896) (lf 1130537656955863062))) (node (node (node (lf 11074117765) (lf 1130534363923857512) (lf 11074117765) (lf 11074117765)) (lf 1126004372394033306) (lf 13872496543863466164280) (lf 139649654702126)) (node (lf 1140973581) (lf 12101532535098123534404) (lf 3227973) (lf 9371765740242601426990)) (node (lf 30239724216359) (lf 1876163) (lf 7516741648) (lf 1130537656284774412)) (node (lf 7583834159) (lf 68726792478797) (lf 12080021520) (lf 138001863180326))) (node (node (node (lf 4765048839) (lf 882780299661443080) (lf 4765048839) (lf 4765048839)) (lf 8523341879) (lf 14093884496544365527102) (lf 12885884992)) (node (lf 954862087519248530) (lf 14430150867) (lf 3318163) (lf 117655797940296)) (node (lf 3825541157) (lf 7852564549) (lf 1597512) (lf 85221681332238)) (node (lf 8929043885775664726162) (lf 16040911023) (lf 94565516541968) (lf 891813891691561016))) (node (node (node (lf 92368171745412) (lf 12348751928) (lf 92368171745412) (lf 92368171745412)) (lf 581699) (lf 3244303) (lf 139654889193596)) (node (lf 1269899) (lf 65426915254295) (lf 3482023) (lf 891797947497889800)) (node (lf 1044936279962452104) (lf 7047274535) (lf 878296496611885096) (lf 1044920335634071572)) (node (lf 855785096552530070) (lf 66528305913909) (lf 94568603549726) (lf 1062957274601717828))))) (node (node (node (node (node (lf 90117) (lf 1130538759554515012) (lf 90117) (lf 90117)) (lf 1107989974220161174) (lf 139104664461493) (lf 138549069316126)) (node (node (lf 9597722763) (lf 1044942872669519940) (lf 9597722763) (lf 9597722763)) (lf 1663171) (lf 3490077) (lf 963857187447832606)) (node (lf 86321998758028) (lf 135254360342678) (lf 3449251) (lf 1130531058946473992)) (node (lf 1417261) (lf 6912794663) (lf 94568939356204) (lf 85222217793558))) (node (node (node (lf 2483101701) (lf 127553751547992) (lf 2483101701) (lf 2483101701)) (lf 94905178124558540946620442) (lf 1144050110474928310) (lf 138550008840236)) (node (lf 774704907278172292) (lf 1035945575395639430) (lf 3211569) (lf 810742496027377708)) (node (lf 88255274378863047984037892) (lf 6241755165) (lf 548880) (lf 85221546704908)) (node (lf 104465350082702) (lf 128108541542568) (lf 138546787221571) (lf 891802896575283236))) (node (node (node (lf 7231862348606289805445) (lf 1071986464089030764) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4094074909) (lf 2089211) (lf 12080578612)) (node (lf 14161436819) (lf 12249124504285601153092) (lf 3293511) (lf 9372080995515052818484)) (node (lf 88859811120685952352403462) (lf 1892515) (lf 10603749406) (lf 698140415144149006)) (node (lf 7583670289) (lf 110016382146554406048989228) (lf 14362001424) (lf 127553751547942))) (node (node (node (lf 13355835527) (lf 108860778528776) (lf 13355835527) (lf 13355835527)) (lf 12953575599) (lf 3285391) (lf 983112)) (node (lf 30238650327059) (lf 48933972254741) (lf 3178857) (lf 698136016694919176)) (node (lf 3825541129) (lf 15638241445) (lf 16912449603) (lf 1130534357884059662)) (node (lf 101716973625493) (lf 7584211049) (lf 86871887822876) (lf 1130533261190987832)))) (node (node (node (node (lf 1204357) (lf 138001997561926) (lf 1204357) (lf 1204357)) (lf 35737953558569) (lf 1135041812513849524) (lf 11274911784)) (node (node (lf 42333143965709) (lf 135255768875116) (lf 42333143965709) (lf 42333143965709)) (lf 97926681115943860034904130) (lf 3490079) (lf 6715398561528040243240)) (node (lf 10671546511) (lf 12691900403601495457864) (lf 3391869) (lf 1130534357481406472)) (node (lf 59926403915789) (lf 16577847527) (lf 94568939716652) (lf 1130512368188047382))) (node (node (node (lf 4630683653) (lf 130852286480472) (lf 4630683653) (lf 4630683653)) (lf 2056383) (lf 66528440295513) (lf 105564793733166)) (node (lf 81604190059559036492267526) (lf 57730333745223) (lf 3350935) (lf 954857684640301100)) (node (lf 125905692598437) (lf 8523603999) (lf 107213658325008) (lf 1130512367516958732)) (node (lf 130854635823246) (lf 15638233256) (lf 139646433427523) (lf 1062939682415673380))) (node (node (node (lf 2617319431) (lf 1130537662861443182) (lf 2617319431) (lf 2617319431)) (lf 8389107741) (lf 14020088513050675216444) (lf 12214730806)) (node (lf 117108525670547) (lf 12249124504285601103884) (lf 3391821) (lf 963870383869182006)) (node (lf 57727112241189) (lf 1876069) (lf 11678277678) (lf 137998239055886)) (node (lf 7583834129) (lf 130307833233580) (lf 17046683664) (lf 130852286480422))) (node (node (node (lf 9740061023700435124228) (lf 129751768203276) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 17114325175) (lf 3178761) (lf 17046683724)) (node (lf 963870386419851410) (lf 134154714497220) (lf 3342697) (lf 738675560167014408)) (node (lf 101716168319113) (lf 16443547845) (lf 85767007789084) (lf 738675560972320788)) (node (lf 828761849185206420) (lf 16443662547) (lf 98966515908636) (lf 16845832248)))) (node (node (node (node (lf 1335431) (lf 1130533262130511942) (lf 1335431) (lf 1335431)) (lf 11511308765289750364200) (lf 2023543) (lf 138549740404776)) (node (lf 80999653353768227677749252) (lf 97926681115943859833552900) (lf 3309861) (lf 7896026211044618059816)) (node (lf 1581213) (lf 2056403) (lf 3539325) (lf 1130538755527983112)) (node (lf 129753983303820) (lf 66528037642313) (lf 95668451344430) (lf 1062934734277804054))) (node (node (node (lf 11074084997) (lf 1062977065811017832) (lf 11074084997) (lf 11074084997)) (lf 1400987) (lf 66528306077753) (lf 11677859886)) (node (lf 11745353871) (lf 48933166948361) (lf 3547567) (lf 819750794525327406)) (node (lf 8412490009117514285188) (lf 1892581) (lf 5100822544) (lf 1062934733606715404)) (node (lf 3154452497) (lf 15906726091) (lf 11274616848) (lf 16845668388))) (node (node (node (lf 4764852231) (lf 16846323828) (lf 4764852231) (lf 4764852231)) (lf 8523358271) (lf 139105000128748) (lf 116561118134336)) (node (lf 117110136283269) (lf 1958031) (lf 3539277) (lf 116555749425224)) (node (lf 31338833174537) (lf 7047258149) (lf 12886237248) (lf 1130511268139532302)) (node (lf 12282405043) (lf 69826572574767) (lf 92366493253648) (lf 1269798))) (node (node (node (lf 9740205152083120300036) (lf 7305739397988488773654) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 1441187619047702584) (lf 3326217) (lf 983152)) (node (lf 1286299) (lf 1761367) (lf 3162479) (lf 1130504670667014152)) (node (lf 101166412497032) (lf 7449944167) (lf 86868935335966) (lf 891797948303196180)) (node (lf 65424767508519) (lf 66528306159701) (lf 138548935098396) (lf 138001863344196)))) (node (node (node (node (lf 7158066364012550996100) (lf 1130537660177088582) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 105565532897460) (lf 113038991888536552793096246) (lf 11543347244)) (node (lf 774704907278172292) (lf 12027736542807803314182) (lf 3260711) (lf 1134999473396187176)) (node (lf 1351843) (lf 137453047988378) (lf 3441023) (lf 698139315498287116)) (node (lf 3154436111) (lf 108807751456828358694338600) (lf 10939727944) (lf 1130538756467507222))) (node (node (node (lf 13221601413) (lf 1099005862830047336) (lf 13221601413) (lf 13221601413)) (lf 4362575925) (lf 1024123) (lf 100067638165556)) (node (lf 1140973577) (lf 1663051) (lf 3293509) (lf 954858784151896110)) (node (lf 88858040197222780681601030) (lf 1876131) (lf 138546787147792) (lf 1107970729880502284)) (node (lf 7583686673) (lf 68727060930637) (lf 12214255632) (lf 108862053597222))) (node (node (node (lf 9597689991) (lf 8560172030501967134728) (lf 9597689991) (lf 9597689991)) (lf 4228243487) (lf 140204511772862) (lf 138551351017536)) (node (lf 954862087049461892) (lf 14295916691) (lf 3514795) (lf 139646433427528)) (node (lf 2751766537) (lf 6778560549) (lf 622659) (lf 1044920335231418382)) (node (lf 1482805) (lf 17114718383) (lf 95662343831568) (lf 1130512370469748792))) (node (node (node (lf 92368171745412) (lf 135252279214136) (lf 92368171745412) (lf 92368171745412)) (lf 614467) (lf 3277079) (lf 6346436651858344083484)) (node (lf 1286173) (lf 65426780905495) (lf 3162487) (lf 1130512367248523272)) (node (lf 127555698237576) (lf 7449927751) (lf 783718705078321192) (lf 1130531059751780372)) (node (lf 1107989974287311026) (lf 68727329169461) (lf 95668115193886) (lf 1130533261996294212))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 13154607172) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1515577) (lf 139104664330421) (lf 94569274638376)) (node (node (lf 7453250302387237781643) (lf 13154058308) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1728707) (lf 3522845) (lf 6420241649148895789096)) (node (lf 10551816850382935736334) (lf 1108003719927611542) (lf 3187075) (lf 1062934733338279944)) (node (lf 3020201997) (lf 16040927463) (lf 107213927055404) (lf 137998775926806))) (node (node (node (lf 4630585349) (lf 138004279394392) (lf 4630585349) (lf 4630585349)) (lf 1564851) (lf 9372058511608756486326) (lf 139649520484396)) (node (lf 94568470126724) (lf 48933166964805) (lf 3244337) (lf 7822230229749414133804)) (node (lf 88255274414891845003001860) (lf 8389369885) (lf 85766403489808) (lf 828747552983023628)) (node (lf 130854635823274) (lf 128108541542568) (lf 138546787516483) (lf 1130512369127571492))) (node (node (node (lf 1105927) (lf 1130534364192292972) (lf 1105927) (lf 1105927)) (lf 8389107765) (lf 2056435) (lf 138550545711156)) (node (lf 46731190509587) (lf 12249052438445024641036) (lf 3342663) (lf 963870381587365942)) (node (lf 1384489) (lf 1990891) (lf 11275624488) (lf 1130485979371716622)) (node (lf 4362412049) (lf 139104127639725) (lf 917520) (lf 138004279394342))) (node (node (node (lf 13355901063) (lf 1044909887320686600) (lf 13355901063) (lf 13355901063)) (lf 12953575583) (lf 3449251) (lf 16912449608)) (node (lf 47832447049751) (lf 64327403610133) (lf 3211625) (lf 1130481580922486792)) (node (lf 7046897705) (lf 16443613413) (lf 17046986878) (lf 1130537656418992142)) (node (lf 134702591025317) (lf 7584194665) (lf 92369446043676) (lf 1130534360702631992)))) (node (node (node (node (lf 1335429) (lf 1044943975603830854) (lf 1335429) (lf 1335429)) (lf 66524816023607) (lf 1103514964915290292) (lf 116559507521576)) (node (lf 42334217707533) (lf 97926090784102505085681668) (lf 3178789) (lf 783718698971414568)) (node (lf 12953313437) (lf 761931) (lf 3416479) (lf 1098963530357309448)) (node (lf 130303739076749) (lf 16040911047) (lf 107214061273134) (lf 137998776336406))) (node (node (node (lf 4630814725) (lf 138004682096728) (lf 4630814725) (lf 4630814725)) (lf 1466539) (lf 66528440295481) (lf 11677532206)) (node (lf 9961448974183116652550) (lf 48933166964745) (lf 3375425) (lf 94565516804140)) (node (lf 99517145063557) (lf 843877) (lf 94568939094032) (lf 85221547114508)) (node (lf 3154485289) (lf 7449976939) (lf 1144052852273938499) (lf 1071946881670430756))) (node (node (node (lf 4764803079) (lf 1130538762373087342) (lf 4764803079) (lf 4764803079)) (lf 1564735) (lf 14020088513050138345532) (lf 12214796342)) (node (lf 99516339626117) (lf 1663175) (lf 3440973) (lf 1144019866924679232)) (node (lf 3825541159) (lf 7315726437) (lf 12080930868) (lf 828747553117241358)) (node (lf 11216124835161132335144) (lf 138554371817644) (lf 774711497837576208) (lf 138004682096678))) (node (node (node (lf 79791760605864921497911300) (lf 130851279847436) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12819226783) (lf 3211529) (lf 117661971955796)) (node (lf 963870386419851398) (lf 117112082825364) (lf 3391851) (lf 85221278269448)) (node (lf 128105521160357) (lf 16443547813) (lf 85769423708188) (lf 85222083575828)) (node (lf 1098977826827436180) (lf 16443662515) (lf 105563585773596) (lf 891820488761327684)))) (node (node (node (node (lf 1597575) (lf 1071965573368102982) (lf 1597575) (lf 1597575)) (lf 101717107974313) (lf 69827109511255) (lf 95669054717996)) (node (lf 81000834017446539126980612) (lf 125357547602052) (lf 3162407) (lf 819747499211669544)) (node (lf 12886196380) (lf 1728667) (lf 3359103) (lf 10402988040)) (node (lf 1062944631225090188) (lf 108807751488355205487820872) (lf 100066497462326) (lf 1071941933532561430))) (node (node (node (lf 13221568645) (lf 1130533264412213352) (lf 13221568645) (lf 13221568645)) (lf 2056363) (lf 66528305946681) (lf 11677925422)) (node (lf 783713206178758790) (lf 57729259970569) (lf 3178821) (lf 7896026214343152943150)) (node (lf 8412526037914533249156) (lf 1925349) (lf 116561319460880) (lf 1071941932861472780)) (node (lf 7583686697) (lf 15906726059) (lf 11543085072) (lf 138001057775654))) (node (node (node (lf 2617434119) (lf 16846340214) (lf 2617434119) (lf 2617434119)) (lf 4228309039) (lf 14093884496544902529086) (lf 117660629778496)) (node (lf 810733704834072708) (lf 16040648847) (lf 3277145) (lf 116556286296136)) (node (lf 57728185999399) (lf 7315693637) (lf 12885450816) (lf 891797947900542990)) (node (lf 12148170899) (lf 13503521126143666995246) (lf 94562832187408) (lf 2056230))) (node (node (node (lf 92368171745412) (lf 9076626836764408348708) (lf 92368171745412) (lf 92368171745412)) (lf 12953567416) (lf 3244301) (lf 16912449648)) (node (lf 1302683) (lf 65426915254343) (lf 3285391) (lf 882790748243132424)) (node (lf 127555698237604) (lf 7986815079) (lf 1134993975838007326) (lf 1130512368053829652)) (node (lf 65424767508503) (lf 68727597867093) (lf 139648446742556) (lf 1044942876092203076)))) (node (node (node (node (lf 1089541) (lf 1130538759688732742) (lf 1089541) (lf 1089541)) (lf 105565532897448) (lf 1144050111280365782) (lf 117659287601196)) (node (lf 85771370446980) (lf 98531217821732469624815622) (lf 3309863) (lf 954855487496159272)) (node (lf 1400995) (lf 6241820749) (lf 3506559) (lf 1130484879725854732)) (node (lf 7449468967) (lf 108807751488355205487591464) (lf 138546787188803) (lf 16845553686))) (node (node (node (lf 11074183301) (lf 1130537662458789992) (lf 11074183301) (lf 11074183301)) (lf 4362575901) (lf 1040507) (lf 105565196386356)) (node (lf 1140957193) (lf 7181279307) (lf 3162439) (lf 963865983540854830)) (node (lf 88859811120685952419553314) (lf 1925351) (lf 139646432993296) (lf 10403020812)) (node (lf 7583670313) (lf 68727060930605) (lf 12885426192) (lf 138001997414438))) (node (node (node (lf 10134560903) (lf 107761266884616) (lf 10134560903) (lf 10134560903)) (lf 8523341871) (lf 140204511707326) (lf 139650862661696)) (node (lf 7822230220957683957892) (lf 16309215443) (lf 3195235) (lf 1135023662652391508)) (node (lf 7046766629) (lf 15906709733) (lf 14227767363) (lf 1130531059349127182)) (node (lf 31339638464533) (lf 1144045712696983726) (lf 95665028186128) (lf 138001058037816))) (node (node (node (lf 11275411590) (lf 891820484265033796) (lf 11275411590) (lf 11275411590)) (lf 680003) (lf 3375389) (lf 7822176177757792567324)) (node (lf 10478164998020038606868) (lf 135804116066455) (lf 3252619) (lf 85221278679048)) (node (lf 3154485291) (lf 7449927719) (lf 783720904101576748) (lf 1062934734143586324)) (node (lf 9076653869361651925142) (lf 139104664576213) (lf 105563719991326) (lf 1071964473856475204))))) (node (node (node (node (node (lf 1106053) (lf 16845930564) (lf 1106053) (lf 1106053)) (lf 35737953558581) (lf 1135041812513980628) (lf 95668786282536)) (node (node (lf 1155085) (lf 1044943972181147718) (lf 1155085) (lf 1155085)) (lf 1613893) (lf 3359007) (lf 774711499985092648)) (node (lf 10551960982613777399830) (lf 66526426882133) (lf 3219847) (lf 1130533257969762312)) (node (lf 7315234853) (lf 16577798375) (lf 94568939651116) (lf 1130504671606538262))) (node (node (node (lf 2483134469) (lf 129752774836312) (lf 2483134469) (lf 2483134469)) (lf 1564843) (lf 66528440393833) (lf 98967723868206)) (node (lf 1171471) (lf 57729259987013) (lf 3178809) (lf 94563100852268)) (node (lf 99517413531813) (lf 8523604055) (lf 86865915133968) (lf 882790748511567884)) (node (lf 130853629149326) (lf 128108541542568) (lf 139646433361987) (lf 90170356072484))) (node (node (node (lf 1006706695) (lf 1130537662727225452) (lf 1006706695) (lf 1006706695)) (lf 4094009373) (lf 2056427) (lf 105565330604086)) (node (lf 46732801187861) (lf 12249124496039062568972) (lf 3424585) (lf 100063611781174)) (node (lf 2751782949) (lf 1990819) (lf 11544059948) (lf 738675560569667598)) (node (lf 7583834153) (lf 139104127590573) (lf 983056) (lf 129752774836262))) (node (node (node (lf 891795199122014343) (lf 9127526408) (lf 891795199122014343) (lf 891795199122014343)) (lf 17114341567) (lf 3514795) (lf 917580)) (node (lf 10256777044238822162438) (lf 64327135043605) (lf 3260777) (lf 698139315229851656)) (node (lf 7046766601) (lf 15906676933) (lf 774708756574732316) (lf 10403037198)) (node (lf 134702591025301) (lf 7986913395) (lf 94568469331996) (lf 1130537659237564472)))) (node (node (node (node (lf 1597573) (lf 1130531063107223622) (lf 1597573) (lf 1597573)) (lf 66524279136297) (lf 9298262528114529304756) (lf 117659019165736)) (node (lf 42333143932933) (lf 97926681079912863791333380) (lf 3195173) (lf 810740296735686696)) (node (lf 1302685) (lf 104576584825608356753915930) (lf 3441021) (lf 1130537656016338952)) (node (lf 95119165653132) (lf 16577781959) (lf 954870335063883822) (lf 1044920335768289302))) (node (node (node (lf 9463472261) (lf 138005219033176) (lf 9463472261) (lf 9463472261)) (lf 1466523) (lf 66528440164409) (lf 11677564974)) (node (lf 11745222795) (lf 57729259986953) (lf 3408193) (lf 94566053675052)) (node (lf 6641602578041397330052) (lf 843843) (lf 105564055535632) (lf 1044920335097200652)) (node (lf 3154485265) (lf 109412288176133265261412394) (lf 10469212176) (lf 1098968479434702884))) (node (node (node (lf 1543626759) (lf 15973179502) (lf 1543626759) (lf 1543626759)) (lf 4362592311) (lf 16980590836) (lf 12885491776)) (node (lf 117108525670533) (lf 1958087) (lf 3457357) (lf 963875881427320896)) (node (lf 2751782921) (lf 7852597349) (lf 12080144436) (lf 1130504671069667342)) (node (lf 11216124825265393434640) (lf 138554371768492) (lf 783718697226534928) (lf 138005084799014))) (node (node (node (lf 9740205152082650513412) (lf 9529769998) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 17114325167) (lf 3227913) (lf 14227996756)) (node (lf 237595) (lf 134154714497172) (lf 3244397) (lf 137997836402696)) (node (lf 128104447385737) (lf 15369543845) (lf 1134992876326379548) (lf 137998641709076)) (node (lf 1499191) (lf 16577880275) (lf 10469605404) (lf 1130512371275055172)))) (node (node (node (node (lf 1204363) (lf 1130534361642156102) (lf 1204363) (lf 1204363)) (lf 106115288719529) (lf 69827109511223) (lf 105564659515436)) (node (lf 95118293049483) (lf 1026937276495052932) (lf 3211559) (lf 954855485617012776)) (node (lf 303139) (lf 2056395) (lf 3383707) (lf 16845438984)) (node (lf 1433647) (lf 108807751488355205487820840) (lf 100066497855542) (lf 1130534358420930582))) (node (node (node (lf 10000375941) (lf 1071984265065775208) (lf 10000375941) (lf 10000375941)) (lf 2056347) (lf 66527500640313) (lf 138550143057966)) (node (lf 9346855575561) (lf 57730333745161) (lf 3195205) (lf 819750797746552878)) (node (lf 8412526040113556504708) (lf 1990885) (lf 10939662352) (lf 1098963530625744908)) (node (lf 4362461201) (lf 1941613) (lf 11677319184) (lf 107762541953062))) (node (node (node (lf 4764917767) (lf 7305793433487435923464) (lf 4764917767) (lf 4764917767)) (lf 4228309023) (lf 14093884496544902398014) (lf 12885819456)) (node (lf 954848892909928580) (lf 130855441318030) (lf 3473755) (lf 1135023662652096584)) (node (lf 57727112241161) (lf 7315693605) (lf 1335368) (lf 1130512367651176462)) (node (lf 16308936883) (lf 16040943791) (lf 954857684640038928) (lf 1130511270958104632))) (node (node (node (lf 9195012228) (lf 1107986671322202150) (lf 9195012228) (lf 9195012228)) (lf 565315) (lf 3162383) (lf 17046683760)) (node (lf 1269907) (lf 48934106488855) (lf 3342703) (lf 1130511267736879112)) (node (lf 127554691563656) (lf 7047274567) (lf 774711505823563816) (lf 85222083985428)) (node (lf 65424633159703) (lf 68727597867061) (lf 92369580261406) (lf 1130531062973005892)))) (node (node (node (node (lf 872488965) (lf 13288824902) (lf 872488965) (lf 872488965)) (lf 499739) (lf 1144050111280365750) (lf 11543642156)) (node (lf 94567463469188) (lf 12027736550504384708614) (lf 3326247) (lf 783720898263105580)) (node (lf 1466531) (lf 8389369941) (lf 3539327) (lf 698140415009931276)) (node (lf 7449468943) (lf 108807751488355205353373736) (lf 139648916504648) (lf 90170355662884))) (node (node (node (lf 13221666949) (lf 1130538761970434152) (lf 13221666949) (lf 13221666949)) (lf 8389140541) (lf 1007723) (lf 12080185396)) (node (lf 1543675923) (lf 1663115) (lf 3211591) (lf 95665565270062)) (node (lf 88859811084653856798556166) (lf 1990887) (lf 10469531676) (lf 16845471756)) (node (lf 4362444817) (lf 62129722466349) (lf 589840) (lf 10402594854))) (node (node (node (lf 13355786375) (lf 891787498916200456) (lf 13355786375) (lf 13355786375)) (lf 8523341855) (lf 3162371) (lf 14227767368)) (node (lf 954862087519248516) (lf 1744981) (lf 3309923) (lf 698134917183275016)) (node (lf 31338833158153) (lf 16443580645) (lf 1335408) (lf 1062934733740933134)) (node (lf 64325255864357) (lf 62129856946281) (lf 117653516124176) (lf 1044936279022436408))) (node (node (node (lf 11275411588) (lf 8560181070686570725444) (lf 11275411588) (lf 11275411588)) (lf 1614019) (lf 3391773) (lf 774704902915325980)) (node (lf 10478164998020038606860) (lf 135254360342726) (lf 3277175) (lf 137997836812296)) (node (lf 11745468587) (lf 7986798663) (lf 878297596391964716) (lf 1130537656821645332)) (node (lf 1107986675685277846) (lf 139104664576181) (lf 10603823134) (lf 1130534361507938372))))))
set_option maxRecDepth 524288 in
private def p14481 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xe2415144f9855e23a20a9c15311ad13d61bc88d089db0d3449542138096084a26fc059123903a603080e888e7011c23943c387c20f0a26dc04b1201136602c88ea89ab0164490443b822e1352186c43b06191006220840085970b2c46144d78bc617f2082c0f1020904260788108824b045c09240ff81de03fa145c27705150a3613b828c852709dc149410781e2041a0a1c119028504ee08c813a853b09e414e413f823204fa09ec1190279115621e845488af10f422b44d18876228a225c43b08950a7e13c829e889b10ec2264459887a1162259c2b111e112162598484899f136c26844c389b2130a265c4f9099d131e28184c6875f14341d742238a1a088a254c50d0995118627a84fe88bf141422f43af89da0eba198c4df06610c3e26b830e844712a4111400588c2001222fc45f0009237e029890c919f0164481420185020802283c2ad0a0d027e1ab809e911f016446f445b8886116a22ec44308b904de08d8136826b046c09a4131823604c2099c11b0265113e220844e85470a0415141d9823e0762097c11b025d114e22084528977092c447429584fe0a5217ec38f05f9104613f84ba88170ac449c414186f20464467814081cf015408c80e708161042478c02b11e123460a888d092770d9c48a489584d22252255c1db01b5127e255849e9257059449548d1823206741f188d091e70ddc47949398056114445288f0919f233c1cd48f184ee0d44478490b84f2242a148c277052124de08c8140926b02dc036493386ee0a6a001c00300d924c6010806e925f02bc00d490b85ee0a7247cc11911f111ce1bc890087d30d441b983e307310dae1f4836b1215108e2398423073124b6211847292570f941cc44e1893e0cc425584e0892b1254282892988d601aa17ec28100ca0bf41514927817601aa492c2710229084e0a981f30426238a23bc50508ed0f0e0c4835505820f0a27bc3d5093e12ac27b4923806a01da23dc47b120304640a78900923b0bdc13c815307062474490c1f11205247e018807492270164489491d91fe0a7248dc31105fd246616081890c35245e01780748943128424a491584fe00ec14a491386fe23fc471c11911c50f0e1d683c281b3079c06c491185e61082073c0bf01cd23ae13c81f711d6240c47fc8ff0985243e026806e921b0dec14d48f391e6127a283c04d06fd0fb61f6823889bb141c26e833089f7141427d43a787120d841d3490b85d2079c20648e38702238a039c3b1079501c6038800100e5242613b80250521241e1c188cc8303060411c4905804a23da481c1190706050246bc11903e2235c0384901833604fa052c101006e02921bfc27906fe0bd414e44eb89d6127a47fc4d9093923f614d88fb9192138a47cc19d027d23de13b835905c20a4247ac47311e712ac262829a91e30b8c148429784fe0a5a477c02500dd23b60fb88ac89d712ac275839691d70dfc17d829c91d312f402684e900de11c626c847084030e3c02f82a283ff07fc1128200810700bc04148e786be0e9a456c119082113f6019805f00f5126624c847989fa11e223dc8d500dd10461bc80550281102e24d84f508f50f3e13788ac81db0d841d040eb81da004407543cd8182035219bc411066e102a19ac3cf066a0f3225ec3770735108e25584ea8247141425e829a813f045c013818b0245020e041809e8843108419f842291cb03e4079809c919b013446648e383e60502470c0130691237e1c1829b84f20a6a46ec27900b20a7246dc1d304712366119818e91af050446ac4b108d5234e0b5818e891f01b4247850708d9129627e84a491a30e6409f88cf8962138a250c5050941233613c829b00da232e25e850508d514060bf81a287df0d2422283ef063511962328500851f09dc14748c98a0a12f2463c117024523161c985be894f017403b4449887611221f5c44507d60c6a228c35105620e6a109c213092a14142534401880a113a052c0c101ad0286050800901490f0620083fd06910c3612483c108990b2e221826708b60e2c22883b101bd0b1e163830d0595230e221826708b9037e220844f08a20fa41b2834881b3036400580de80ff046c019836d03ca05ac09a407d80fe001c03e48c187c60dcc1ce44d586a6048a231c46309aa0c2a081c0f3020522fe13f811b0082006a279c50509e522f63b18761063522ee45c84e489770dbc02082948217136425d40e9821603a400b80b49173141c247465f85c6197a042c0f9010922de27a84d491670b4445948b587a206a2459c2cf035122c606080e88bfb17f408785ec8197033c065801a915f02cc0bf81a88bc7044408985e2915b110c1ed845c897312e423ac4fd08e913be27e84ee9157110422844b78a0e12da454c4bb09b2124a453c17f0509229625b850709c9228e1fb824508950eae0bf81a487530ea419983aa9143119c288489b810e0edc44d489f8716107a44ec5150a11226612188988c7f0fdc31f489b82fe064a447c43b111d226621d832507ee112a44bc89104e512be257847f8a1a11fa142c127031d0a0e1418285063522560e9889382fe08e207ec0ef064a03f2448c50b095d223e192844a852f0dac14b44b18a0a1252234c4690961145e16c82ee8a17143428544878a2e121a446c51d0917136c24545158a2e1452241c5150a2e12b2233c4670905) (q (ReplayFast.packedGroup 6 0x22e425141cd839a010401a86ea839b1bd401987a0825b04b40e6857d129613bc375823303260cec2b483e10ace03e407a858d08de12942c885888b1b02f400e8319062a249c0358747009a0b443d2457d839a04b44a584ef039a08cc0c9833b025a15a41f0856701f203d404f8491094a16442be80b50dc515f6277823303260cec096856907c202f42b3823303261762277c1cd0466064c19d812d0ad2159c00e87210dbe0d5c0ad88c7091a12c44ae8722839b08cc0c9833b025a15a42b384ef0e4207340a38722839b0d5c1f0801d01e603d44638491094a160c38c819f124a0732277c33b006a08cc0c9812d0ad20f842b380f901ea15f42c6809f092213bc25283c30b2202d43a84591833e02e40e7458d806a03e407a87a105821a7c0cf8589816a1d1a2bec03507c216242be87a08b1300d40a3861b05821eda2b4c5670e6a1eb42b485890e1200d43fe82c10d0e051c3e545898ad21cd405e815b0b9915a639a801d028a027c24984710ad200d438480bd028a0c6418a892700d622f402682d1102915a639a87fd09430b0430d412d8466064c07b80f9117e04b43fe89190e6904b607c80f7117e0cec019823303260eb41f0812d09421b7c391814f0ad112861f08189094215f616086ac8943062437a87b7052706740a78684825b0f8401e803301f203dc45f801d028a04b42be818905261bd405e87b7033a0df402581cf094204fa2c2c92d12b50a4e0c480f305820d541e1869f0cfe1a8c278819d02160a4c063876c8afb05141f083ad00661b7c3918569833a0df402584f789ee04fa19dc23301ee08a407c833b0b0a046c00d857d0ad2062439a8723034a0f840ce85908ad308cc07982290e66210c0d287c7033a163404885688afb08cc0c9833b045206942be4585867608cc0c98229034a159c2bec57d0a1a160e07c80f50169159e2b389870e65159e0c281890f551436286819f03361f2a286c319062a1d240ce88bc867708cc0c980f7045203e419d82d3034616242b3811b117e161400d82810b061c8c38c87270e52014428682a705521cbc0b786de8b0706242c1857c8acf08a4119819305a6068c19d80f701f225040c485670afa006c13f85838b060b043db819b0ea1250639187190e42066c0c3857c8acf08cc0c9833b01e606242b38583011614b22c4c0f701f225040c4857d036a16242c3801a8b0b03dc07c858492830514391814702a21c844a0872e8b0b04cc08d83390035094612882728b0703dc07c85830b0a006a4a5c94b028e056c376494b8f3e053c3754833906605740a8879e90671ea40a387c2867703dc07c88330036252c3fc833b0529252e3e3811b0f56051c3998977091a12c44a582cf1021252e1c18059129520ce11981930f8e1ccc13f82810ff22044014838300b220cc3d5818506b6051c463848d0962252e1cf82d30ebd20ce3e3828110220e0c13f87f900520ce40998145129620cc0b78705017a0aa4466494b828a1f1c140881100b20e0c13f87f9054e252c02c838301f203d424e88e9027e1d7c0cb80b493130ddc466457f927e10ea2bec0f701f215fc2be801a930f061c390498580de249c026871905a21ca2098c1e50261100e04880fe87ff0ffc2018348867f0cfc199840c8357091c04480fe834f06ac11381a68daf0fdc1fc86d6857f097c1958458810b0afc042496f889e22ac1b2896f0795260e190844c916b029c45a445587a61152186c3210619133e1e984588587133c161451b882e115c28d843893030b64180497f84be115c446810892fb0edc0c9431f863e0fd422544bb87ea12ea28dc4650a3525ee20c845692f3096420b845692ab25541614481858a132c24044cf899e1442097c03d025d07f6070841303f9232e02582ad070601bc465829c92ef0d6c0134927808e249a4bac383027d123e01380bd091d25ce01180bd091e259a1acc2e706b125c61bc843708a125be1a2840c89570d6c255496d892611c4035496b807a0db40f4813492d302ec466496786a6009a4b2c1850b99258e1bb82af00460d4c4ac4961803e23324afc35306e60f8c49f8026926b007c023893492bb012c47c495b817a01c24acc42300d903560f180d48247048c246491586c2245214bc03f052d255e164895589960c3a47cc37d11f1254e1be84da92a30d6c147494f86fa007c05b81a1129b01b446a813e9297130c14d494580a22512013c027030a231a4a4c2f3053d251e02a81f1126d251604080b90739250e1b6813492830d8c099493f917213941cc493d80b20e0c47c48a98066129a349c14500f913061ad88c711520a42231c90b05ee118c26041ff840a07fc0f88692895700b4148812505be12aa49cc37902ae04fa498c04b02ae24c2495c38300b20674282428d80560a32485c0571215248645282e8923b053426a44b986aa02040148189012a12e4147428d85c60a32486c05d00e9240e17b85c28c9307d417c86489203232444748f1869e10cc1cd435986b20a4224cc35109e90e7e0cd813e800b0014056439d83361262002c47900090ba61cf832d07390a5e174829691d7017c27f47a58f461e9418d48e980a2066c1bc813e91af0d441cc48d1911e228e47f88ce8bfb014c28645058a0a223a2f1c34f08660e7a286c88f0706066c2824499815a126409f4505898a140e24f813e89ff) (ReplayFast.packedGroup 6 0xf4119818f0e2a0574397832d06d2024c05e82cf053a203219dc2cf10190cb60a787c2853b007c026806d08d6232444787c2845f08cc11483dd039f0b4c0d1415d870a009c119818f06d20e82049c0f901ee22fc16780930ad21c02049c093055215a440640938ad21fd201ec027046603dc07c803d0126036445f818f08450366167815d056a0abc06c415d8df20a9c37a4093807a024c0ae82b7055e1cb40d4882b05a2059c1f187a70eb206144b383e10b2106a605e816706320c543d28815030a259c1f18491094a073c0ce87ba82bb024c01e86df0e121bac1f1818502ba259c24884a50b221b8c16886f905561bf2049c03d046603dc11480f9117e024c36f87090dea0f8c15386f905a21b8c0d480b9033e1772049c0f901ee22fc0b382b5055e1c9c3fe87ed017a0dcc16887510102011c1ce87b6807b00f4117816701261cb400f80bd053a0cec4c4832c86770a74117803d01261cb407c80f7117e059c168833b08e213a441583e90fe10cee49a8758865b03e407b88bf02ce20543f6858507d10a76117803d0e5a059c14e82d3059e1d54172c93508d612c423987ba853b08bc01e872d017a0cb2049c22f05ca0f8c19d87210e6a008c1678729053a024a211c36700e50a76169829c867708bc0b3803d003e02f419d847485cb08bc0b3803d0e5a02f4172842306770cec3d342e585ca1e9a23ac9890847059c18c83150f4a25cc1abc04b0f750cee0b3897312be011c41582d50eb10cb600f809285cb01344b1429d817602f438c422f807a1bf206ec05909e9010e0ae8966807b00f4021871481b30b3c3f64043900a03e407b88bf02ce1cf43d8804312cd00f638a8167007a10dc012822f01b212d425b84b109ca0fa414e88d705ca037448787ba85cb012c09f81bb00d90a7601e8437045e036425b84e507d20ddc172422f804a0d4423684b705220c1c117847109d20fa4427846b11920a3440f846b09621f4c23982d50ecd0a36026829c807b00f40b3828d08e213a41178450851b00f40b3828d06a2036425b84e507d2114425e82e586f21eec06ec2cf05a21cd449a876081b3059c012835109660a4447b82df01b21c9405e893500da1d3402682d10fb103664ad80f30e36036439b403d851a1b7c378803d02a21bb201ec03d06f21bb201ec02906a203dc079839b0816139437384b711720a4447b897705be1c3437581e7007a0372146c35101ee03cc0b2822f0736102c27284e9096e22e4238828d0dbe1b9c0148977052223dc37582df0e1a00f40f480dc851b00944ad8984845f0de43e9418986ce0a5204ac37508560e6a029c04d02be01ba020c2f51195009e19d82330326009c39980410ff2014c38280330ace02540c4875f046608a42c182d30349062640880b90baa056e1528826812b0b3c013833b00a61c1401987ab0466064c02087f90e6606244bb849108ea00742b380310efa210c0ad8229062a0b44459875f033e025417682890d4106260a387c682b7130417188268127059c4c44053804e08cc0c9833b00821fe400e873300a61eac01e87f9018a024c096c2b3104d03160a787c68127024c23684b70efa1fe40798315104e0bb414682e30d5202443404093818a209a029c15b12ee124c238895b124e0aa404940418e66007402080350ace1eac382815b017a014c035804b0f8d045e024806a818b256c49382ad01271d7c168881080a7056c236846b117212c4463832d104e014c40887c700960e7c47c875f05aa210a029c2ad0c31009e19d8233032604b401382e5045e06242508315006a00c4176801d039a1fc43b8811703120b3c3f683570fea014c04f81450751014e13c848d092211d41698751010202e402980930bae031422f435786ae0f940ae83770556128a172c23303260cec0968027045e1bf416786f908460b040e686f506ae0b9445c84e509e21c041f2815d06ee0aac1cc4423804e04b419d8233032608bc16786f90dfa062400e84b9039a0b9424884750846025604080b9012912e615286a6894724fc04f442385a61b8a172c1211296027a117c01d0dbe00d401980310e4e159c39082e50e5e15f438d87210e4e08bc18a873703da0bc425142e586aa0f940ae843b117213941678729054e0ddc1cc4027825a009c17282cf0e510b96013812d06760b4c38c82e508460ab43964423803a02ec026806d08d612c43918383073d0b960a78722804f04b419d801d017a009c172842309720b4c3ad44b9809a0f941a68167055e0ddc4ac4423809a02f400e842309721fd402087a902b625b404f44b9817a0aa425c442387ca0d340b382af06ee108c49a42e5803a0b3c406816705ca11b416989270ea90b961a6831901ee0c5407c84b71172027c3d288bf0fda0b0415a828e8087124c238895a804f010c0ad8357004e124c238812d0676007416782e5091e24d402682ef85a61d52172c57d02b60d5c013849308e202f400e82e5009a01aa172c1890466064c40c8121045e0c5440482b30fda00fc0f6877305de078417286a489e30e140764043825a0e1419d804301a70d8c1d04043831208cc0c9857d08a61ebc278838500d21ac435780ed07ee0fd402186a301a61aaa2bec35f0ad30e141d044f1870a0b0407687a089730b0425c412d846608a40d2812c89df13c4085828e89470b9c0f086a487c3))) (q (ReplayFast.packedGroup 6 0x8a40d180ab00d205da06ac8d9018a203439482b50fda108c0d440c5855e0ab441140ab808601ac2e788d9008617340d885d280c701a401880ab02ee08a4031823303460114003806b004e0b3c0c480c50f861e7c39180d50f6d03160188045018a20dc3d687350ffa035615a8972818b0a7446c8031008a010c47c849d08e201b406a81a10d0a11bc15a8494815700c40318065008a001c0218069015605ec167841100d6031409687610eb61d2424c8750825b02dc2358471096213a408b847312a620da08bc7c30f960fa43db40c580d6104424880d5018a0ad43db878908e612742388116818b0354248872f0f1e1f0c24780c481ab1d6c15a8750818b02040a140b780da24d406a40ab8062018c03580ab059e1432055c2290062018c11981a30c0d01ae34981850e29019e01c8369031a04ca017c007005e00c2013c027018a019c3af806300b601aa033c0c5004e019c3c9805d00ca01ae3828811055a209a033c12d0ff2009c003806700d61c1401187ab06de0a52035c02700be204405580e1062a01aa055c12d01561fe2033c12d0ff2019c055c1690085019e0708027062a019c02f881100d7209c180890280cf04b43fc81690e66020405b814501c2029c3e38027008a1c14033806b08d60cb4055406b804e01140354143815624a205bc15b025a1fe40a180b702d21cca196c1a1065d050e05387c7046608a40d1814f0336173a062c32d0e0a04b43fc8027018a1d7c03181690e66007c0a140c58f8e0cb438280c5025a1fe401383670f260194408838302d21ccc00f80b711990d9e05387c7065a009c0708067065a1c14062812d0ff2009c02281690e66253c197c2cf10850cb606280f5004e011418a805b00be01743af87c710221e4c413830107060bdc48586830bbe13140548502818b0514062815b80fa1c12096c12d004e056c3828025065a050e3e387051022050c413432d8f8e056c382812d004e08cc11480630ebe068c0cd80bb0bb5050e0a780450706050c3c9806108f61d7a0adc7c7025a009c1198229062a016c02f805d0ebe068c4088793104e0c040cd82f70d7904b60ad812d0e09056e013805f02b62042013c0e3004d05a601d88e481c708cc07980f9013a028401c819080e305a403840ab823211dc258813f027602ac19780e308bd0b9e1958108853f0d340ab8398839b20543ca87cb028620aa0d9c325049611320c2c14f0fa5042e1c483a08087010c08580b901761b7a085c0430062001c08586df0e32018c03087290e461c7c0a781850e4a1cb415684de830b0354396814385ee232a06ac0f701e6008414e80d50e35042e0218031008a02f4371806300c21be437686e907061bf417b81cd098a127c0c281b30216050c0fb8710839b1bb41c1829e830b23e416987088217010c3768145129605443808363070e0e8a021c03100ba017c02d810b00861ca405c875482171c7c05c8742808700c402d810b01e603d408a822905ee09d4018805d062a017c180804282171cb405c8758808708a4018805b0466068c31881af03661874469860e807b00cc03b4031804e08cc01e810b0066063c0448043006203cc114831501ea04541768275043225bc19a414d830a053415382b1101106163f687f505561fc20a6c2e7101904d6028839c821701dc01e408986ce00d414a4043865a08cc01e814d0066063c09a80890062007407981cd0e361dc43bb818500860ac42e6867b0926022c0858950839b0c5401882ed0066181423781850e5a0b8c3064089806200cc03480f3062a0734390876b0f4e0bb417186890cfa02242e8432d807a053401984a11065053603a803c826b00f40a6847902690536250872f0466046c006818f0f5220cc0c2832c826b12843fa8135029a1cbc01e82d30eb602e411980f7062a03e448f882305da1de417185e10a6a06f400d85d70066063a173c2a510450536250872f05a61d6c05c814c826b1284397803d026a009a0a6c4a10e5e00f411980f701f214ac00d8033031e25943d44135906e1fd411980f704520c5407c87c3034a06742c1875b0172173c419814d06d200cc09a87df003601fc0f1883b05e21de4173858e8943009c18c823304520d741d28385071206942c182d6892b1cbc0c287a888df11bc393448f8eb6066c3e1447981ee03e413f8035003511be0c287a0816b08cc11480f901ea02d416a81a4865b03dc07c85770af2006a149c14f120d05761ae856882530cac4bf40ad80da235447c40938096125447c407385a21d6a01ec03d01261c04094807305a20cb4397875b010220dc0cf8047017a007c056847908de249a094c03d012601cc1198229101a0694039803d012620dc1bd8701009a1cbc05e801f046603dc07c87c3029e067409f849d08e201b415487f5117e063c3d48177030a0a4a049c48f00e60c64049838905ad024e247823300e6024c0c7802706ba057408d80f701f20a0400d81290749124600f80250e4d123e07c823300e608a407a8475834a02d20aec31905ad024e013835d07960cf41d04073804e024c039815c87c30f8415682a90fe10f863f682b310110a76011801f0e4101ce1ae807282bb009c0498423007a1cbc38087f5003e0cb40ae87a912ee0d6c24984710676123c49a804d05390cee154833a853b203416a875a82bb0da40394093804e) (q (ReplayFast.packedGroup 6 0x92c12b40ad84c602b2146c2690519005e00b809c84e70b2416e82bb063508862438515044108ee11d8272848b09140c8431f86f224da139c253042209ca18cc261042e09d2116c389069107f6243851503fa08b411040ad82fe02b428c848904410a4e24285131131097e1278272815b092c192847f0a1602b2110c25f0441095e14f88a1032106a612b81a884db0f6c1d540ad815a226c226407582fe09b4149401186be1022005c00b002201d201cc03912850c5601c803703d50c3e1318274820f0cac12f8106860f101422942e784be0b9a0c0c44703010bbe1eb83d9069107f6195825f090e14540fe42e5871e107a15fc31305d90966257827283d307a40c6810284ab095412c429f8496024a07ec24b01f90a3612f828c853b074c0fc40ab84960c94055422f8de6059438140e5870e107a06ac32904be0354072822e851f096c14742938166068a146c17f03460eac05383d1051a0b9a147c3d3039a0a3644682be850709b44494259882e1152124c28301bd091e11e809284530a241634225844a08a2117c88d020d07f606c81fd020d031e12980c684430afc45a82e6830b0f6c0c241d5844a07aa0e6c32b0441031e2848513018e073203cc05b00f106ae058892e81ef03dc0ea8892819b02a412d81aa81930324066801a845308b40d2418584de22ba051c249064a028c0c242218152042210fc0d1020507861278896839b11a413941ab865204220d4c0e50652041a0c8c3bb1305061619281aa830705fc0c8416984b2146a039c2a700e500be1c1802e82bb0acc32f415b86f20a7a029c2ad00a5055612e84ce804f0d3c013415382aa25c20a6c2b71261050e028839e826f10fc1d74117848e045a06cc32b01b1035612c80d4815b092c056413180b225d2096c36d0261048e1598904805700ac1ac412182a223a208bc3230805042e208893b031d033e067810281b3097c22b40d5864e25ea063c32b090e145408381f508ad024e1918092818b08b405bc127032102d611f831e815b0c9407f40ab81fe028e24285130899024e04580fe80e700941a8837700de13e4236846b096e23241488307051901c6110821f061d01ae011835309f1018e0258938808b12dc45c84aa805f242c47f8946804f0dd4213839a803f0784348401d803a1c5401780310086007c02f80270b7e02240a6401f805e00c4013815d00be007a017c02f11c900ee02c8072804300b41ad88c6803f0c6402d82d6803b009c00e801f004206241f0401f804e007c1ae810b0076009c00f801d11ca018c021806b00620114036846b0962057440a88f90f7500ee00e80270076018e011802501e603e40c4849100e21e8201dc01d11ca00ea023c01511c100ee013801f02ba01ac0218293119a0dec3e5401d81260084013801f00d6011c003803100761edc3dd82a9003a1f2c031837b12d21d22049c021000e00c401d801f00d6009c02583e1008e018c286809308d612c447c813f07062052049c01d00dd011e1d88385045e0f6c023407387061412031c233045206942c14047801a003c1ae83b107ba04b41e44021803e009c1c4835d0741007e034806b004e007c010893b008e0abc15a87ed11ca007406c87fd05a21d4405d80930f6d011e010801f004e24ec03587f5055220340128047067620dc04987c2804301ac119822901f203d401087c300e62034051800700c602ec3ad82d308e9018e1c180628147239400f4073803e02b41408021003e03dc07c80730f52046c01c801a80e7007c01087c300d6012c0b487f5004a011c036846d117212dc03480f302420d6c47281770522049401b8779018e1792023c0bb00e5008600f8069004e011c00e80250046008449d80aa808f028c167801f0146011c056806b004e24ec3db80b500961d4405d806d0a1a02da023c01f008e02b600388e4808f028c1678351050e028c03580b50a1a02b402380b7017601b205bc46b08e212c42748939022d02b63a480ad009613d2056c319062a0b4445e40ab8f421dc41b48067031a04dc0f1817a8147007c05580a3003a2392051c8e5016e00e40358319062a060c05688b908761e9405180bb05a61d1a056c0ad08da12fc03680bb12660bba05bc0f3014102b602683568157007c03580f3015601341bb80ad11ca028400e803903061eb4091843a815b0ddc03580f307c602b447280a1003a00ec01c81830f420d4c2bf40ad86ee013403588fd07d102ae03580f3102a23940b480a1003a00e43f681830f460fa445d843a814701ac4c44071831a028a031c01d1199007e03580270062010c022806300e201840a180b7015a02ac39187bb0f06007c1bb806d08d6232448587be815701ac01880710286009c03180b7015a0184022804306f20314248801f00421ca438f80ab0e6a1c6c06e8153069e1c941b58736818b00c4022804300d601b423584b112720674018806b00c20732056c031008a010c39787c3106e007c05640b781aa02dc062880c816f0abc05b414385a601c2055c72f0e3e1c8c39d82af09b101c6031806b015601c440687550e5202dc172412d81be08a422d40b7856a10443f6407180620114003804300d604b4157837712c20ddc157806b0e3223d405b80710e4904ce1a8828e825b00c4022804300d61cbc3ad801f018a01b423584b10f860e0c26d40ab8466) (ReplayFast.packedGroup 6 0x95436882190d8505ee222844102d9056e1f2815a82db079410b413582f600ec0b6803d0e061f140a28003809607d440782cf05a220e43ae837d11f202ec24e813508e2000a0fac92b0bfa08ba0bdc03b02da00f438184110fee05be1598824807700f401d817a81a71114221841d083e0bcc0f782a8807705bc01d822b04620c4c08d8363045a034c1c3838503f607d417f822b088609d41b5832d0d921b141b7c41510a90cb6221820d0d9a0cb442a436b88861b1c36d86d9083221520fac231045607ec08d8363045a0c4c1a5881d05fe07d21a5c2ad10610aa6451820a82df0d2c01d803d02361c0c1b1822d0df60e84377838300b2051411a822b088608c41c3838503f61c4c0d2870b11c607cc0ce849d02de130c4a4422d888e1114140822c80af0b54385403b807a00ec3eb818900ae1f6c1c4817a80af00ec3eb8189007a1bcc0a2829906961f841c383850fd2015c24e84c30a0e1f7201dc03d02f600f4379836b0fb60aa43da814500760e141b7403b8f6a051401d836f92561f9201dc145088e110c1ee819700750dae223844502360a041a587e106c608b21a5c03d072205ea185c04b09d211c415142c990161fcc416838d03110a9e167870a85470ad4477429b869a0f7c1cb41f5846a08ac0d284430f7a205c0f9819d02df1adc35a84150d7105ae0b586ff10160aa43f9416b82d61bdc15687ee82d70a9415986fa8277111422180e4807b11141158443046205ac45481f9007a0b94118822b03f2110c18983010841015e3da87e5059223e201ec8a90276015c0b58145007a0c4c18282c1046208ac0fc816f03ea202c3ed87bd0f16207414d81f105f21b2a14dc42b086e1fa20fac2ab0f821f74417836b00b210b4471834d07ca13aa0b7c16f054e0aac3f9416f90160ac43f7413b82de210201ec05f0079020e48087c480af05bc0b58057028a020c25887e10f8a04ec0a9c8a90f2104ee02a84d503e223e4407813b073a20e202bc083119212c40b58145045608c445481f900ae0de4090815300aa251c47c874f0fca1f7448582d50fb5054e222844306261e1c3a281530f360b443c5830100b2109447c838b0f2d054e3c681f3122604f43c5819d05aa1e5a02bc8a9010623243c2815305821ef402b829a82a722a43c2816b0f6a08c411581f9028a020c0a984e7116e13ec18981f5071e1f443e083030c9107d61a5805f0502111c222811b03120d243dc836d0f9e10cc18587d103ea0f9c20d82f305450c2e2228443084a0bcc185434b888a110c1b88375083e1f42185c7c105c20c2a164c7db00b21ed2041c16f028a05ac27181530f8a12d4041880f007605bc3e2819d033608be41c82d30eb906262238445023609fc1b78348810705bc3e2816b088e08d418b823704560c4c08d828103121fdc117883f04460db4095882505d620f417088f700521cc404181a30eba066c35d422f82de05ac0c487f704ee0a043e287e1028a111c222822b0462046c209838103e607ec117834906960da41b68835107a0f9c164883906f60e760cd82d50eb90dee3e281f3046a08ac16a81a30c510b260ce83ad059108be3e281f3046a08ac1c681a5045e20e20c4c2810f8a1f842238235062e111411b822b0462046c1b78223069220fc0fd838d03e6069441c819d0d65054e0198447062e111411b811b02a60a040e7836f04460d241b8838d06f613b40c48437085a20ba0c4c8c1031221121bdc37b0fb9073e22382350456110c0e787d707d21f941c688b307b9073e1408447062e111411b811b039e088c1a48371071a0e743ff8803085a23021cec35107d20e6c216884c86cf21141f487fa839f0da41b681cf06f21f243e783e50bc5073e27688f1108d054e11a822b06ce0e740e781530fb61ed416985fd0e9d0b061bb83790f79054e223844302a60e2c1ee415385820e7c4018153105d0e7e21681f304be0d4446887ee85831ef43dc87d1085a0b021cec447088a046c13f836f06920dc41c5839d0f6a13b404487c8873b0e741bd84ed073e244c0448812873f0224445437b8fd202541a6837a873b1f74276836a86cf0d9c3ed8817118210dc405436786ee0d9c3f287cd09da21141ce80890ffd0e760a9882c86cf2304495836686f702243f1436b811220a21b3c7b5086e1f021acc3590eae1d2c06e876286b3232425881210f9a237c3de435586a20d3c40042c186a20a9c25e425f86f20e6a12cc20d04bd05260128355052100e60f28038805f05240174225844a218c44082b311110896112886705522212112c2a5055a2172036c04b029e01b2105c38311b9061e160802909de0f0a010c1870041075e105861080e7075c1778224809b0134039406b82c201aa029c02300a508ce119897d003907fe07081fe847b08f412c80fe861b2284186435784c60eaa117c19d0c51058e117816302ce1f82197c32f11060aa4443433b865e2164153885e865f0abc15a887c865b105c20c86ce82e7046c0b94295852a00341a4429d85821a9a030c061053902d605a823f112d0c4618882d686530f04227415582aa22740c8424981e6092210bc36d0811076610b821903b10c9e1b6840e85bb0b3c461425d86ca103a067c099019d073612e81cc83fb09a40fe42c98232138409e4241847e1132111c38f07dd05f60be824104450aee1b483c884af)))) (q (q (ReplayFast.packedGroup 6 0xa941588038809b09fc19c834110b20a0442b82ab0742216a01ec30d022d00ae015829e80730e844304033864a0b0c0d9402b81161202014c333067a0f2a013c1f3033a04f2012c02d05210006208800080171fac21b88408007092c44b81b28003013400080030016203c0918702801700941b180a50df604cc01488168007013441080a5000201ec00580030f89002e052814f0f8900060268001026e0004015802707ca013403d80250626002c01987db101610dc0b282e909ca12dc259877512d6206c17582e10d39002e005803382460a9a005c17b004e0d34026807b0df6206c00584b709ca202c21882c1072900ae026807b005600cc01c817b10360c4c40582eb05c21b4a01cc069072200940ad403387ca009a015c001059e2142014c03307a2009418b807905ad0006014812306e6009c1ef834d00f6000437b81670732138c25887b9033a018a000c029004e0d3403d8025030e015c01586e100721c3c00084b709ca01f41f4400180f61bfc47b800109ea1bba015c07b069a061c1ef83b7004a059c1f484e5096e052416f80670072174c05d803d00f600ac03682d10e8101b603d80250882078c06d406780f6009411a8193025a1ce4015871d03c604ba02bc07b0722058c1f484e309e60dcc01383df075a015c1ea819d0ddd015e012807b004e0f7c1f480290ba602ec27184f306e60eb41ea82d1033a1d2a014c02707a20d34026807b0fde061c395802907d2139427184e9096e11c403386fb02920b7c03d80570f1601fc40d802b00d901fe222844106da101a033c04d0fde009c1a6807b004a019c405807f096625ac3ba407f8fde206c015891f0ee9019e02d8358801701343f7807b062601fc40d802b0eea0bac0054029809a00a2013c04d004e05ac409402982a21ef2013c07b004a111c222811b0502029401387f7106a019c1b48731069200a43e28371071a20e40ce8119029e02f4025894c804f0b3c013408391ee22940cc4027804e01f6012815102ce13f43774027804e01ec012823504561ffc3dc81a5033a1a32013c28100f6111c18b8237023601f41b383e906d2088c0e7884d02f6009c425407d89c612c403e87cd02420b443b1407d80f600941f18698809b01f40a28377010601ec1aa804d02da0e6c0b784e2809b20c418982eb028a020c03d8025009a054c34b82e105c61c3c005877e82a705140418831009a0ddc03d815305c21f9c3878437031211443cc84e31192242a0a9c31305d6020c03d80250d2d05160418831028a01ec01283130fee01f4175883d05c21a5a041c831028a00940a981570fee1c0c041896b057e05743bd4083810605140ab87f7106201ec18982eb007620f2041c14502ae1fdc418807b08820c4c03e82eb107a1b5c21a82e10d821f840f1808282af054c41881e5086201f40ab41e582a607940b386f683cb05140a98025088a11040b181f506da25ac0f282bf081d07d6418831305d6054c03d803b02ad054e03e8831028a0c4c17581f50fee20f40a982e105320c4c07082f7060219b20fac1f502a21f3a005c025001507d60fa883100f60ddc21881510f720b8423141f5831205443c2418980660094486416f9192223c3dc407d86da01f2041c7f70ef600ac04184b481b71a6c34b83fb0d1d002e01981e30016036a0b5c44708820aea0adc1630c21055e38781570f9d051601283a880fb0094222844112d60afc203407b80f601f4208816a82670e141d2407d804a01f203dc07b024604ca03dc07b014a051420887f6828b0adc03d84110fe504d60f98694826701ec0fa4123804a13f203dc12305620ad403d805f0dfd01ee03d80330dfd01ee37f802500f5048e01280a502de046627e8702814b046c1b1822c80db02943ba405780920a8a01ec2d10ec900ee17086d4804b00f40a2803b026a015c37784110f7200943de804d0f8100963e08281056a111c18b8237023600943e8822306d20db43e487cf07ca048c2188920804b0ad41a88025088a11041ba842b012a102c272876f096e078c09988f705be0c9c3e74057828a00f409a837900da00ec0ad84e309620484372805703de085c46484e502f61c3c1a786ff045e1bec08c82b103e9046638781ef04aa1c4c1f382810dfe12dc08c8447088a1104189811b04be06241a486f705d60da413b82e10e0e137436e83b90515097e11a822b071a0694385819d0d7d0956222844305c908be221805905560dfc10589110e25015e09e88cf033a015c37d4217807a00ec036813502f61c3c21886fe82b701b401e815b03eb104437b415b807a01b409a837902b61c3c0a286ff033310c4228415b82f600ea036c13500da056c157804b11e5056e03684b109c61274238813500760514208817b06aa012c0ad82a302db200421887f282b70de412f8397056e0ad41f182c882670d4415a890880db012c09a814500da0adc15a82af026504de3f782cf0ffd04ce47c82c880db00ec222844102da051401d8135082201b4185804b028a04d420884e311f204843ff875305aa24043f7406d86aa051402588f902420de449b81ef02b60e641cd81f5004e085c012827700c606ec0dc8199028a012c47c8379126e0464036846d08e212dc09981371211085e22284431006227c3ff41f590960b4c3b241378882110c1fc83f507e60cc415e81370a32) (q (ReplayFast.packedGroup 6 0x4a000c11d0236063c0004045847e07842254031847e084403184d08027004c022852d038214da009c52f0b32070c2c040018002099c2b280010062098c00982190a8a152c0d68546802700041a3826704c20d0c20f804704c6004c02580490b16015c2bb404b8236164c2bd8417041e21dc0a38874809306b40d78528802705cc006801300ed011e00082610aa100c600082650a8200c400082670ac900c60008049000209840238551049a153421e80f10061011e1958001049a14642448109014e093402384588093098c2a54047833e0674437403183a205f42a3400180020474009811f047203cc018800d0032026a022c1bf0396161a020c1cb0abd00fe134850080770c8c045823c801f0f1c0c6800f03d500e60bf8097015e021201ac26708b5006e22d845d071622ac1d8801a801f003c039402f801e0ca2016c00f0191009e00782ee804b003c0d54023801e0ffa010c00f0195007e00782ca8037003c06f4015801e0d22008c00f0035002e08980a0800301e4000801510820ea400a884100222084005817106961c5a000c7d5001e004441080151082007c22384450886008c428838500020d242cf82f3088a110c20e836f0b35000600087b306c20d7440380211091008e008892b1041007e0088821003e214401c84c5093e24f43ea401f802a21040088821070a111c22187d50706016410584c5093e04fc0cb83dc802b1f540088821002a214441882ab00021ecc1a980dc802b004441088310faa0aac00087b306a6052c02c801510aa025447d837e802b00043d9814b05560e2c069401180f220c40088855045608c41898015100e007c3ce830305f21f5410181f70d8a0ac4159884111d61c5a00fc015100e004442a800b00ca008c42087d50702007c159871702e20b4448b8769128a1cfa00fc00f0022215400a802310820e242238445003e201c189835f10a60bac214803a804700043d9880706b600b4005844508820dd421582b10106102c22888530f0213940f380c1096e0114012803705be09740364015802200541c48841004e008c15b8717006a129a011c011002a0e24011802790aa210421587d5045608c4189879d0606080c17c81f70d950056008885500021ecc00a884106a6009c04a84e3096200bc3ce88ed0fa900be0088015004e008e032802f0e2e1f5400087b310aa21041a9809509ca22e4011812503b613a423884e309620dd4005804b029a24dc3c081ef007e0f34458810d043500be0328922804f004442a8015108210ac1ba82b70e2e0b3c04482d110a221243b4829b09c61f5425881a100a204fa00ac00f088e11141b082948023009c420813b002a01e4008401f8aae0d22008c00b088a110430482150022214c332863f0cc5005601388410faa20c41c780010f66007c0a38014803f111c222805f008e1c5c1b082b3100d0056013884110620e3c00a8717056603b440340158016009c4208831071e00043d98231062605c41d388e7123e201c17588530f0207b400a801e804f0bf43ce883100021ecc01387170faa052c1bc8055005e0ac440382cf01120b4442888490ed20eb41ef81a109ed00be17e879d0faa015400087b302960d4c017814103de0952017c0010f66002c01387170faa052c10082f306a60bf43ce8831088210c412a885303de22b407384970f0212dc14b81e7100e0cdc16f8024804f0bf43ce883100021ecc011816100920adc037846b096209543ea81ef063d002e013871700a6002c020884100b600bc000806b0f65016e42a804100a6009c00587eb00021ecc38b815f0faa05e409a404180a6002c3f580010f66009c38b805b10aa010442981df04261f52020c05b10aa009c38b87eb106200043d9815f00460d7c02e822d104201043ea405d80b6215401387170fd620c4029800b00021ecc3ea81f3042616540ee82b30f020a5c403405b80a604ea005c7eb001604ec42a842f1061002e005883080a707bc3f580010f66009c38b815f045608c43ea81fb03f20bf441088cf093a11c40298830805f095441040278fd600043d98235045608c41898159004e016c02f805d0ed2068c3ea88210f3a07e40cd81f100f6215418282fb0d69009e3ea883100021ecc3f58159004e1e7403f8821123a00bc24b88b900f901fe115823103f209543ce883100021ecc3f581590626215418182f909fe05d40ff4027906200043d987eb02b208ac11880270936118403f82fd10aa07ec217838103e6027c0ba8694813f003c223844509fe0e24179841b07ce214c1af8597069101fe3f58831004e12742618497117200043d981591042223c03ec0010f660aac1528841100e2454044873f013e212203dc001088a110c34580e502e9009e00087b302b2009c4108383119e04c40a181ef032e03a43b4402780021ecc0ac82fd10aa0e04013814310a20b543b4407980021ecc0a387d480db201c42480010f6608d439f819503160a72034c2d905d50186007826902fe074c44a80f701f208cc18a801b00c2068a010c901091a008200ac2e10029019e0ea827480c722441284057882e083c09c8876809b08240b4403984161f5200ac2e310e1003e2ac800f002a01dc19c827f050200e4026832f055a0adc159887e809b0d041d0403986720d0401c827f05020cec1d0886480730ce41a08281009a) (ReplayFast.packedGroup 6 0xf632781cb0b7d003e43c800f10f500c60028075022900262fd86350c7218a4316832b072605a2002c0050c56016c2db4005837206ec2de400380060024002803d0cce186c1de85c1014600c201ec003000a0cd401e80088017002c046808b0bcd00f601f861f007a044c2f8403f8776044c050886b0016023412b85e6801716bc04885b4800b0024002800b022217fa018c1130bdd002e08985c10cce17bc005866b015a0a3c317400b8b82199c1e781bb0c5d00160028009022617142f8829f08fa1214243851300160444300400b8b8a002c33b80ad039a18ca005c5c5079e18cc12d80a9019a041433880e10ce612ec33782dd130100160048031001600240898004806b18e40dd85ca800b00d400285e9051e16ba002c257000900d601a85e9037616ba01ac25700a6172c2db850f04ce00d423284130b8e09d4102803f0b720fdc4628438807f08640da85b280170024005803184e2044426b82570b61002e004826302fe002c1108509048a02b418781130b5e17ac10c81c900b9002e0048113079e172c12b85f4800b0cac1dd824b00a602ac0aa85090a22023c2a4848708ce041c173800501f900262e486690012188c046867500d60cd4005886a8013172433a80090cd219d42e480310cf2044408986030be60c8c045817f061e098c110847d00b2191410c81c90c2500c633a85c9079e00260dd8636800701cc0018009006201443334031888600fc2e281bf0c3e0104325826b0ce600c4300805501ea043c44a85f10c820a4c1234031837e187c19080310c82074c021889300b5010622180450c02015412781bf0c3e043c2f8808b007602ac0eb8207076e01043204045808a19ca02ac1b70c6501161278321047e083412c80b5008a12b433783f107ee121c32081a90ce2145c01d80d10be100fe11f81910a22119c0dc803f00ae01542fd85b7048e043c2f44057847e0644288846700ae16c42da8117021e16ba02bc23f032214442338247037e179c08785f880ab00fc0e581850b61013e0e585b4807f08fc0c8851308d206e422181c100ae072c2da82050b6e00fc2dd804f0b8e08442dc403f8a2611a412c85c68013000c32b802d0012185a016c1c30b79002632b85bd001206ec315400984de09b2001c07900aa01c402a800301f6002401f84d70ca2191c01685bd07760c8403284c90a1211241f880630a3a122c17380b9058e0a1c03486530512193a032c51500c7018c06c403f81f6135c2de803f0386185a01fc5bd051e0a34315400980aa000c028803f039616ec004810f0b610156001865700ca192c02a810f0c01015633a86570656015433940658b8a06fc30f810f0c0206dc14686328007000c33585f50cee19e412b85ca8007000c03d8071007e0194328403f839607042da81b90b6e0a3401f80b30b6101ee00186670cae19d42f88253007a187c2e28247036e00ec23e8633040a07f401f80b30c01000e00186670ca201460e585c0800701e403d807100ca0eec12981cb038216bc2dd85b50372071c05580030b6e16cc04388a700a101ee32b85c50cea17c43258253036e06fc045803b0c66187c05581d7040e05fc1db80b70c8101e632e85cb039619da039c67500e3196c0e585c880cb16f412b85ec805b035432a867100130c8411f80c700c9001e0048007013200b2037c61f022e17c2036c26911b501ae1dd83bf0c4501961dd8240800b02fc00240638c8e105c32c402d805a040a02fc01d00be08ca030c1b50b6d005622088ab00960052021c01d0086017e1db80e280bb1794305861104ae184a01bc05d006e1934108863a80bb00dc3234051840e16e201bc051006d016e0db81cb0c65004604b80108057044c015401181320042015c5c30056195200ac3c7078a005202cc24301fd00ae0e58670800b00ac0024055847e25e4241825880670b64202830701a2087c49d82f08057016c089855b0066015429f832300b200ac29140598a720c8c088827704fa09ec04582c509a6132c242809300e201642ba832b0b590166088801f00bd00ce088855b0a7e03bc191803300ba01842ce8571003e22ac2d083b7087a0cac02c405d84ee09f413d853b00ba149c455843d06560edc4aa4061864609dc13e827b01160b1426684d30996131c2428093002601c40888543065601842d4801f0b55018613b827907260ae403085630802153a02fc8ab076e169c21e805f00b215b202fc32b0ae5015600f80550b4a14e42b6802b84ee09ec015405d80be14cc292805d006614ea02ac0550ade0c8c2d140618612157202fc27100b7016c291401b84de006a020c0c5008100ce13b827b00650166077805880bb14c400f853c80b715840e5855480b309f413d83230116255a02bc23f04a1015619283210ad5014e1dd81b280670eec019402187fa0084013804680a30834104863c806f190c1038658802f00dc00b80d6801f0be417a887280030004007401b8002006a027c00100c100be000802e805b0004016401980020062013c001004d009600080248047000401140218002008200fc001003d0056000801480230004008404b87da113a024c12b0305011e05881a6800b013c0408004808303d4141401988820922000c0010a41004e12180928003010400081130aa500361d0839310d100060068019013a047408d8001031e))) (q (q (ReplayFast.packedGroup 4 0x1104131817f00be012c0138356800b001c30f80050c6606bc2e24005803e001c33b86671156113c1b283cb076a098c089806f08fa121c0888601000a0b9a003c0070016186c0d8862e8017001c00f88ab089e0d941e583b102260284005863903621892005c00b10da0f4c30a81c30b6d001e00385c10386186a003c8ab0052113c1b281130142002c0038621001a1862003c4411156113c1b283cb07660edc1318345038606f400e82750b66060418d80c303b1001605381a28003000400286570c3e06fc2e24005800a00b430b40058382013a000c005000218cc32b81b70b89001600280010cae18440e285c4800b000c02f80010cce195c2e28673003619dc129800502fe1104003803b0be2043c300828d0c96035420b86710252036405385190a3e12a4234823b0c8202e40938033030619bc0d383b7063a09cc013400784220834320806d0c9500161e380488003000c018800502fe22ac0858011021e05fc07988ab089e00f4007800703d2063c0808000801f05fc07988ab078a113c1b2833f081a006400a83eb04d20b3448d821b006e00ac075800e800306340bf83c50882008c036800107b20874023807702ee0e241124011915605fc08583c5089e0d9401783fd004e004401c80208023033c08182ed05b6004401282a10621) (ReplayFast.packedGroup 2 0x1c08981110012002c0e4806080130444003844f07e2007c18c800d04320022006c319000e113c1f8801f001209d41138127050a100400b80668013003400481bb0bf50026007828f0c4e18a41048008801f06ec31a400d8b8e16c42dc85bf0b760cac1c9804c801716cc303828f0bed001e22788ab06ca)) (q (ReplayFast.packedGroup 1 0x400280070226002433385f10c66007c33b88ab076e044430085c5039a022c244847f0952004c32084010cde08a43304009800a001c00f8035000a) (ReplayFast.packedGroup 0 0x6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14481 : (runProg 6 (evenMask 217) (s14481,get4 s14481 0) p14481).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h64 h76 h80 h83 h88 h94 h103 h104 h112 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u112 (R u104 (R u103 Z2058 103) 104) 112)
  have u100 := (R u112 (R u104 (R u103 Z2061 103) 104) 112)
  have u120 := (R u112 (R u104 (R u103 Z2064 103) 104) 112)
  have u72 := (R u112 (R u104 (R u103 Z2065 103) 104) 112)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u103 Z2410 103) 109) 112)
  have u110 := (R u112 (R u104 (R u80 Z2476 80) 104) 112)
  have u108 := (R u112 (R u104 (R u80 Z2479 80) 104) 112)
  have u128 := (R u112 (R u104 (R u80 Z2481 80) 104) 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s14481 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6560,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1411 u83 83),Z2989,(R (R (R Z4933 u12 12) u76 76) u120 120)⟩,⟨⟨(R u1 Z195 1),(R (R Z7740 u64 64) u128 128),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u113 (R u65 Z1701 65) 113),Z3455,(R Z5150 u100 100)⟩,⟨(R u80 Z708 80),(R (R Z2237 u108 108) u111 111),Z3860,Z6006⟩,⟨(R u93 Z1083 93),(R u49 Z2590 49),Z4326,(R (R Z6232 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z6600 u64 64) u128 128),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u29 Z1472 29),(R Z3048 u124 124),(R (R (R Z4963 u12 12) u76 76) u124 124)⟩,⟨(R (R Z297 u72 72) u102 102),(R u103 Z1810 103),Z3545,Z5424⟩,⟨Z883,(R u45 Z2337 45),(R (R (R Z3974 u12 12) u72 72) u76 76),Z6046⟩,⟨Z1167,(R (R (R Z2675 u100 100) u120 120) u124 124),(R Z4587 u100 100),Z6362⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z6672 u64 64) u128 128),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u29 Z1505 29),(R u109 (R u93 Z3141 93) 109),(R (R (R Z4987 u12 12) u76 76) u120 120)⟩,⟨(R u65 Z434 65),Z1943,Z3647,(R Z5610 u100 100)⟩,⟨Z960,(R u113 Z2513 113),(R (R Z4054 u12 12) u76 76),Z6104⟩,⟨(R u24 Z1216 24),Z2754,(R (R (R (R Z4742 u12 12) u72 72) u76 76) u102 102),(R (R Z6424 u83 83) u108 108)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6850,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u93 Z1580 93),Z3321,(R (R (R (R Z5017 u12 12) u76 76) u100 100) u120 120)⟩,⟨Z512,Z2150,Z3774,Z5956⟩,⟨Z1005,(R u113 Z2551 113),(R (R (R Z4107 u12 12) u76 76) u120 120),Z6154⟩,⟨Z1327,(R u24 Z2844 24),(R (R Z4885 u72 72) u120 120),Z6512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6574 u108 108),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1417,(R Z2994 u124 124),(R (R (R Z4942 u12 12) u76 76) u100 100)⟩,⟨⟨Z261,(R (R (R Z7781 u64 64) u108 108) u128 128),Z261,Z261⟩,Z1723,Z3462,Z5320⟩,⟨(R Z748 u16 16),Z2256,Z3873,Z6014⟩,⟨(R u24 Z1111 24),(R u113 Z2604 113),(R Z4356 u120 120),Z6254⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6636 u108 108),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u93 Z1491 93),Z3055,(R (R Z4967 u12 12) u76 76)⟩,⟨Z308,Z1822,Z3591,(R Z5466 u100 100)⟩,⟨Z921,(R u45 Z2395 45),(R Z3986 u72 72),Z6066⟩,⟨(R Z1198 u88 88),(R (R (R Z2679 u100 100) u120 120) u124 124),(R Z4723 u124 124),Z6378⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z6688 u64 64) u128 128),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u29 Z1509 29),(R Z3179 u64 64),(R (R Z4996 u12 12) u76 76)⟩,⟨Z491,(R Z1948 u40 40),Z3671,(R Z5671 u100 100)⟩,⟨Z991,(R u113 Z2521 113),(R (R Z4065 u12 12) u76 76),(R Z6118 u83 83)⟩,⟨(R u24 Z1220 24),(R (R Z2781 u102 102) u120 120),(R (R (R Z4749 u12 12) u72 72) u76 76),(R Z6432 u83 83)⟩⟩,⟨⟨⟨Z141,(R (R Z7026 u64 64) u128 128),Z141,Z141⟩,(R u93 Z1590 93),Z3339,(R (R (R Z5027 u12 12) u76 76) u102 102)⟩,⟨(R Z559 u76 76),Z2182,Z3799,Z5966⟩,⟨Z1009,(R u113 Z2555 113),Z4136,(R (R Z6168 u64 64) u128 128)⟩,⟨Z1353,(R u113 Z2921 113),(R (R Z4907 u12 12) u76 76),Z6528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6582,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1426,(R Z2998 u124 124),(R (R (R Z4948 u12 12) u76 76) u120 120)⟩,⟨Z267,Z1736,Z3491,Z5345⟩,⟨(R u112 (R u80 Z813 80) 112),(R u109 Z2322 109),Z3878,Z6022⟩,⟨(R (R Z1143 u88 88) u94 94),Z2628,(R Z4408 u120 120),Z6272⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z6652 u64 64) u108 108) u128 128),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u93 Z1495 93),Z3066,(R (R Z4973 u12 12) u76 76)⟩,⟨(R u103 Z345 103),Z1832,Z3619,(R Z5479 u102 102)⟩,⟨Z931,(R u49 Z2505 49),(R Z4007 u72 72),Z6080⟩,⟨(R u24 Z1205 24),(R u113 Z2708 113),(R (R (R Z4734 u12 12) u72 72) u76 76),(R (R Z6398 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z6700 u64 64) u128 128),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u29 Z1556 29),(R (R (R Z3208 u94 94) u110 110) u128 128),(R (R (R Z5003 u12 12) u76 76) u102 102)⟩,⟨Z504,(R u104 (R u103 Z2010 103) 104),Z3677,Z5752⟩,⟨(R u24 Z996 24),(R u49 Z2525 49),(R (R Z4074 u12 12) u76 76),Z6130⟩,⟨(R u29 Z1255 29),Z2787,(R Z4792 u72 72),(R Z6444 u83 83)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z7291 u64 64) u128 128),(R Z166 u12 12),(R Z166 u12 12)⟩,Z1606,Z3357,(R (R (R Z5043 u12 12) u76 76) u120 120)⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z2187 u110 110),Z3816,Z5986⟩,⟨Z1035,Z2575,(R Z4215 u100 100),Z6194⟩,⟨Z1368,Z2946,(R (R (R Z4917 u12 12) u76 76) u120 120),(R Z6542 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6590,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1450,Z3018,(R (R (R Z4956 u12 12) u76 76) u100 100)⟩,⟨Z290,Z1765,Z3501,(R (R Z5378 u100 100) u120 120)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u109 Z2326 109),Z3882,Z6030⟩,⟨(R u24 Z1149 24),Z2651,(R Z4538 u120 120),Z6284⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6660,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R u93 Z1499 93) u94 94),(R Z3074 u64 64),(R (R Z4978 u12 12) u76 76)⟩,⟨(R u24 Z356 24),(R Z1839 u40 40),Z3635,Z5531⟩,⟨Z941,(R u113 Z2509 113),(R (R Z4035 u72 72) u120 120),Z6092⟩,⟨(R u24 Z1210 24),Z2742,(R (R (R Z4738 u12 12) u72 72) u76 76),(R Z6412 u83 83)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6841 u108 108),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u29 Z1566 29),(R Z3235 u64 64),(R (R (R Z5009 u12 12) u76 76) u124 124)⟩,⟨(R Z508 u76 76),(R u109 Z2110 109),Z3756,(R (R Z5776 u100 100) u124 124)⟩,⟨(R u24 Z1000 24),(R u49 Z2530 49),(R (R (R Z4084 u12 12) u76 76) u100 100),(R Z6142 u108 108)⟩,⟨Z1304,(R u103 Z2832 103),(R (R Z4809 u72 72) u120 120),Z6498⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R (R (R Z7717 u64 64) u108 108) u128 128),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,(R u49 (R u1 Z1675 1) 49),Z3385,(R (R Z5056 u12 12) u76 76)⟩,⟨(R u109 (R u93 Z664 93) 109),Z2199,Z3830,Z5994⟩,⟨(R Z1039 u83 83),(R u49 Z2579 49),Z4256,Z6210⟩,⟨(R Z1407 u83 83),Z2962,(R (R Z4922 u12 12) u76 76),Z6550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z6564,(R u1 Z4 1),(R u1 Z4 1)⟩,(R Z1412 u83 83),Z2990,(R (R Z4935 u12 12) u76 76)⟩,⟨⟨(R u65 Z221 65),(R Z7748 u108 108),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u113 (R u65 Z1704 65) 113),Z3456,(R Z5271 u100 100)⟩,⟨(R (R Z722 u94 94) u110 110),(R (R Z2238 u108 108) u111 111),Z3861,Z6008⟩,⟨Z1095,(R u49 Z2591 49),(R Z4334 u102 102),(R Z6242 u83 83)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6630 u108 108),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u29 Z1483 29),(R Z3050 u124 124),(R (R Z4964 u12 12) u76 76)⟩,⟨(R Z298 u102 102),(R Z1815 u100 100),Z3546,(R Z5434 u102 102)⟩,⟨Z906,(R u45 Z2338 45),(R (R (R Z3975 u12 12) u72 72) u76 76),(R Z6050 u83 83)⟩,⟨(R (R Z1195 u83 83) u88 88),(R (R Z2676 u120 120) u124 124),(R Z4615 u102 102),Z6366⟩⟩,⟨⟨⟨Z87,Z6674,Z87,Z87⟩,(R u29 Z1506 29),(R u109 (R u93 Z3147 93) 109),(R (R (R Z4988 u12 12) u76 76) u124 124)⟩,⟨(R u65 Z452 65),(R Z1945 u40 40),Z3649,Z5652⟩,⟨Z962,(R u113 Z2514 113),(R (R Z4055 u12 12) u76 76),Z6106⟩,⟨(R u24 Z1217 24),Z2757,(R (R (R Z4745 u12 12) u72 72) u76 76),(R Z6426 u83 83)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z6855 u64 64) u128 128),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u93 Z1581 93),Z3324,(R (R (R (R Z5018 u12 12) u76 76) u100 100) u124 124)⟩,⟨Z524,Z2151,Z3793,Z5958⟩,⟨(R u24 Z1006 24),(R u113 Z2552 113),(R (R Z4115 u12 12) u76 76),Z6156⟩,⟨Z1347,(R u24 Z2847 24),(R (R Z4904 u12 12) u76 76),Z6516⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6576 u108 108),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1418,(R Z2995 u124 124),(R (R (R Z4943 u12 12) u76 76) u102 102)⟩,⟨⟨Z262,(R (R Z7848 u64 64) u128 128),Z262,Z262⟩,Z1733,Z3465,Z5328⟩,⟨(R u80 Z755 80),(R Z2266 u12 12),Z3874,Z6016⟩,⟨Z1114,(R u113 Z2612 113),(R Z4358 u124 124),Z6260⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6638 u108 108),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u93 Z1492 93),Z3060,(R (R Z4968 u12 12) u76 76)⟩,⟨Z321,Z1826,Z3613,(R Z5474 u102 102)⟩,⟨Z922,(R u45 Z2398 45),(R Z3988 u72 72),Z6068⟩,⟨(R (R Z1199 u83 83) u88 88),(R (R (R Z2680 u100 100) u120 120) u124 124),(R Z4727 u124 124),Z6382⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6692,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u29 Z1510 29),(R Z3181 u64 64),(R (R (R Z4998 u12 12) u76 76) u120 120)⟩,⟨Z492,(R Z1950 u40 40),Z3672,(R Z5695 u124 124)⟩,⟨Z993,Z2522,(R (R Z4066 u12 12) u76 76),(R Z6120 u83 83)⟩,⟨(R u24 Z1221 24),(R (R Z2783 u102 102) u120 120),(R (R (R Z4750 u12 12) u72 72) u76 76),(R Z6434 u83 83)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z7030 u64 64) u128 128),(R Z162 u12 12),(R Z162 u12 12)⟩,(R u93 Z1592 93),Z3351,(R (R (R Z5028 u12 12) u76 76) u102 102)⟩,⟨(R Z561 u76 76),(R (R Z2183 u108 108) u110 110),Z3800,Z5974⟩,⟨Z1029,(R u113 Z2556 113),(R Z4155 u102 102),Z6178⟩,⟨(R Z1354 u94 94),(R u113 Z2927 113),(R (R Z4908 u12 12) u76 76),(R (R Z6532 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6584,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1437 u12 12),Z2999,(R (R Z4950 u12 12) u76 76)⟩,⟨Z268,Z1737,Z3495,Z5357⟩,⟨(R u112 (R u80 Z819 80) 112),(R u109 Z2323 109),Z3879,Z6024⟩,⟨(R (R Z1145 u88 88) u94 94),Z2645,(R Z4410 u124 124),Z6274⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6654,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u93 Z1496 93),Z3067,(R (R (R Z4975 u12 12) u76 76) u120 120)⟩,⟨(R u103 Z346 103),Z1833,Z3620,(R Z5522 u100 100)⟩,⟨Z932,(R u113 Z2506 113),(R (R Z4015 u72 72) u102 102),Z6082⟩,⟨(R u24 Z1207 24),(R u113 Z2713 113),(R (R (R Z4735 u12 12) u72 72) u76 76),(R (R Z6400 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z6708 u64 64) u128 128),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u29 Z1557 29),(R (R Z3209 u94 94) u110 110),(R (R Z5005 u12 12) u76 76)⟩,⟨Z505,(R u104 (R u103 Z2013 103) 104),Z3679,(R (R Z5770 u100 100) u120 120)⟩,⟨Z997,(R u49 Z2526 49),(R (R Z4078 u12 12) u76 76),Z6132⟩,⟨(R u93 Z1281 93),Z2796,(R (R Z4795 u72 72) u120 120),(R (R (R Z6446 u64 64) u83 83) u128 128)⟩⟩,⟨⟨⟨(R Z167 u12 12),Z7344,(R Z167 u12 12),(R Z167 u12 12)⟩,(R (R Z1629 u16 16) u64 64),Z3359,(R (R (R (R Z5051 u12 12) u76 76) u120 120) u124 124)⟩,⟨(R u109 (R u93 Z654 93) 109),Z2189,Z3818,Z5988⟩,⟨(R (R Z1036 u83 83) u88 88),(R u49 Z2576 49),(R Z4239 u120 120),Z6198⟩,⟨Z1369,Z2949,(R (R Z4919 u12 12) u76 76),(R Z6544 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z6592,(R u65 Z34 65),(R u65 Z34 65)⟩,(R (R Z1462 u76 76) u124 124),Z3023,(R (R (R Z4957 u12 12) u76 76) u102 102)⟩,⟨(R Z294 u72 72),(R Z1788 u39 39),Z3503,(R Z5380 u100 100)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R u109 Z2328 109) u110 110) u111 111),Z3883,Z6034⟩,⟨(R u24 Z1154 24),Z2652,(R (R Z4578 u100 100) u124 124),Z6288⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6662,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u29 Z1501 29),(R u45 (R u29 Z3115 29) 45),(R (R Z4979 u12 12) u76 76)⟩,⟨(R u24 Z359 24),Z1871,Z3639,(R Z5544 u100 100)⟩,⟨Z957,(R u113 Z2510 113),(R Z4043 u72 72),Z6094⟩,⟨(R u24 Z1211 24),Z2748,(R (R (R Z4739 u12 12) u72 72) u76 76),(R Z6414 u83 83)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6842,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u29 Z1567 29),(R (R Z3260 u111 111) u128 128),(R (R Z5010 u12 12) u76 76)⟩,⟨(R Z509 u76 76),(R u109 Z2116 109),Z3763,(R (R Z5787 u100 100) u124 124)⟩,⟨(R u24 Z1001 24),(R u49 Z2532 49),(R (R (R Z4087 u12 12) u76 76) u102 102),Z6146⟩,⟨Z1307,(R u103 Z2833 103),(R (R Z4816 u72 72) u100 100),Z6500⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z7732 u64 64) u128 128),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R u49 (R u1 Z1678 1) 49),Z3427,Z5073⟩,⟨Z671,Z2209,Z3850,Z5996⟩,⟨(R (R Z1040 u83 83) u88 88),(R u49 Z2587 49),Z4258,Z6212⟩,⟨(R Z1408 u83 83),Z2965,(R (R Z4923 u12 12) u76 76),Z6552⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z6566 u64 64) u128 128),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1413,Z2991,(R (R Z4937 u12 12) u76 76)⟩,⟨⟨Z244,(R (R (R Z7753 u64 64) u108 108) u128 128),Z244,Z244⟩,(R u113 (R u65 Z1705 65) 113),Z3458,Z5313⟩,⟨(R Z745 u16 16),(R Z2241 u111 111),Z3866,Z6010⟩,⟨(R u24 Z1107 24),(R u113 Z2602 113),(R Z4336 u102 102),(R Z6244 u83 83)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6632 u108 108),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u93 Z1489 93),Z3051,(R (R Z4965 u12 12) u76 76)⟩,⟨(R (R Z299 u72 72) u102 102),Z1820,Z3547,Z5436⟩,⟨Z907,(R u45 Z2339 45),(R Z3979 u72 72),Z6058⟩,⟨(R (R Z1196 u83 83) u88 88),(R (R Z2677 u100 100) u120 120),(R Z4715 u120 120),Z6368⟩⟩,⟨⟨⟨Z88,Z6676,Z88,Z88⟩,(R u29 Z1507 29),(R u109 (R u93 Z3150 93) 109),(R (R Z4989 u12 12) u76 76)⟩,⟨Z466,(R Z1946 u40 40),Z3651,(R Z5666 u100 100)⟩,⟨Z989,(R u113 Z2515 113),(R (R Z4058 u12 12) u76 76),Z6108⟩,⟨(R u24 Z1218 24),Z2769,(R (R (R (R Z4747 u12 12) u72 72) u76 76) u120 120),(R Z6428 u83 83)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6863 u108 108),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u93 Z1582 93),Z3333,(R (R (R Z5019 u12 12) u76 76) u100 100)⟩,⟨Z531,Z2152,Z3794,Z5960⟩,⟨(R u24 Z1007 24),(R u113 Z2553 113),(R (R Z4118 u12 12) u76 76),Z6160⟩,⟨Z1348,(R u24 Z2853 24),(R (R Z4905 u12 12) u76 76),Z6520⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6578,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1420,(R Z2996 u124 124),(R (R Z4945 u12 12) u76 76)⟩,⟨Z263,Z1734,Z3488,(R Z5330 u100 100)⟩,⟨(R u80 Z806 80),(R u45 Z2299 45),Z3875,Z6018⟩,⟨Z1140,(R u113 Z2613 113),(R Z4388 u102 102),(R Z6268 u108 108)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6640 u108 108),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u93 Z1493 93),Z3061,(R (R (R Z4969 u12 12) u76 76) u100 100)⟩,⟨(R Z323 u39 39),Z1827,Z3614,(R (R Z5477 u102 102) u120 120)⟩,⟨Z923,(R u49 Z2490 49),(R Z3990 u72 72),(R Z6074 u108 108)⟩,⟨(R u24 Z1202 24),(R u49 Z2682 49),Z4731,Z6386⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6696,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1553,(R Z3182 u64 64),(R (R (R Z4999 u12 12) u76 76) u124 124)⟩,⟨Z502,(R u104 (R u103 Z2004 103) 104),Z3674,(R Z5716 u100 100)⟩,⟨(R u24 Z994 24),(R u49 Z2523 49),(R (R Z4070 u12 12) u76 76),Z6126⟩,⟨(R u24 Z1223 24),(R (R Z2784 u102 102) u120 120),(R Z4784 u72 72),(R Z6436 u83 83)⟩⟩,⟨⟨⟨Z164,(R (R Z7033 u64 64) u128 128),Z164,Z164⟩,(R u93 Z1593 93),Z3352,(R (R Z5036 u12 12) u76 76)⟩,⟨(R Z563 u76 76),(R (R Z2184 u108 108) u110 110),Z3803,(R Z5978 u83 83)⟩,⟨Z1030,(R u113 Z2557 113),(R Z4175 u120 120),(R Z6182 u83 83)⟩,⟨(R Z1358 u94 94),(R u113 Z2928 113),(R (R Z4910 u12 12) u76 76),Z6534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6586,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1441,Z3005,(R (R Z4952 u12 12) u76 76)⟩,⟨Z270,(R (R Z1761 u100 100) u102 102),Z3498,(R Z5360 u124 124)⟩,⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R u109 Z2324 109),Z3880,(R (R Z6026 u64 64) u128 128)⟩,⟨(R Z1146 u94 94),Z2649,(R Z4474 u100 100),Z6278⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6656,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u93 Z1497 93),Z3068,(R (R (R Z4976 u12 12) u76 76) u124 124)⟩,⟨(R Z347 u72 72),Z1834,Z3632,Z5526⟩,⟨Z933,(R u113 Z2507 113),(R Z4024 u72 72),Z6086⟩,⟨(R u24 Z1208 24),(R u113 Z2714 113),(R (R (R Z4736 u12 12) u72 72) u76 76),(R Z6408 u83 83)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z6712 u64 64) u128 128),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u29 Z1564 29),(R Z3233 u64 64),(R (R Z5006 u12 12) u76 76)⟩,⟨(R Z506 u76 76),(R u103 Z2022 103),Z3729,(R (R Z5771 u100 100) u124 124)⟩,⟨Z998,(R u49 Z2528 49),(R (R Z4079 u12 12) u76 76),Z6134⟩,⟨(R u93 Z1286 93),(R Z2810 u39 39),(R (R Z4803 u72 72) u100 100),(R (R (R Z6448 u64 64) u83 83) u128 128)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z7520,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,(R (R (R Z1654 u88 88) u94 94) u128 128),Z3375,(R (R (R Z5052 u12 12) u76 76) u120 120)⟩,⟨(R u109 (R u93 Z660 93) 109),Z2197,Z3823,Z5990⟩,⟨(R (R Z1037 u83 83) u88 88),(R u49 Z2577 49),Z4247,Z6200⟩,⟨Z1370,Z2958,(R (R Z4920 u12 12) u76 76),Z6546⟩⟩⟩,⟨⟨⟨⟨Z35,Z6596,Z35,Z35⟩,(R (R Z1464 u76 76) u124 124),(R Z3046 u124 124),(R (R Z4960 u12 12) u76 76)⟩,⟨(R (R Z295 u72 72) u102 102),Z1789,Z3505,(R Z5399 u120 120)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u45 Z2334 45),Z3885,Z6036⟩,⟨(R u24 Z1155 24),Z2653,(R Z4583 u100 100),(R (R Z6292 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6664,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u29 Z1503 29),(R u45 (R u29 Z3121 29) 45),(R (R Z4980 u12 12) u76 76)⟩,⟨(R u24 Z365 24),(R u45 Z1879 45),Z3642,(R Z5545 u100 100)⟩,⟨Z958,(R u113 Z2511 113),(R Z4047 u72 72),(R (R Z6098 u64 64) u128 128)⟩,⟨(R u24 Z1214 24),Z2749,(R (R (R Z4740 u12 12) u72 72) u76 76),(R Z6416 u83 83)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z6847 u64 64) u128 128),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u29 Z1568 29),(R (R Z3261 u111 111) u128 128),(R (R Z5011 u12 12) u76 76)⟩,⟨Z510,(R u109 Z2121 109),Z3767,(R Z5850 u124 124)⟩,⟨(R u24 Z1002 24),(R u113 Z2549 113),(R (R Z4095 u12 12) u76 76),Z6148⟩,⟨Z1321,(R Z2835 u120 120),(R (R Z4822 u72 72) u120 120),(R Z6508 u108 108)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),(R Z7734 u108 108),(R (R (R Z192 u72 72) u76 76) u100 100),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,(R u49 (R u1 Z1679 1) 49),Z3451,Z5081⟩,⟨(R Z694 u16 16),Z2235,Z3854,(R Z6002 u108 108)⟩,⟨(R u29 Z1044 29),(R u49 Z2588 49),Z4314,Z6214⟩,⟨Z1409,Z2978,(R (R Z4926 u12 12) u76 76),Z6554⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6568 u64 64) u128 128),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1414,(R Z2993 u124 124),(R (R Z4938 u12 12) u76 76)⟩,⟨⟨Z247,(R Z7776 u108 108),Z247,Z247⟩,Z1712,Z3460,(R Z5318 u102 102)⟩,⟨(R Z747 u16 16),Z2245,Z3868,Z6012⟩,⟨(R u24 Z1108 24),(R u113 Z2603 113),(R Z4354 u120 120),Z6252⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6634 u108 108),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u93 Z1490 93),Z3054,(R (R Z4966 u12 12) u76 76)⟩,⟨Z300,Z1821,Z3581,(R (R Z5464 u100 100) u102 102)⟩,⟨Z920,(R u45 Z2394 45),(R Z3983 u72 72),Z6062⟩,⟨(R (R Z1197 u83 83) u88 88),(R (R Z2678 u100 100) u124 124),(R Z4719 u120 120),(R Z6374 u108 108)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6680,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u29 Z1508 29),(R u109 (R u93 Z3151 93) 109),(R (R Z4991 u12 12) u76 76)⟩,⟨Z478,(R Z1947 u40 40),Z3654,(R (R Z5669 u100 100) u124 124)⟩,⟨(R u24 Z990 24),(R u113 Z2519 113),(R (R Z4062 u12 12) u76 76),Z6114⟩,⟨(R u24 Z1219 24),Z2778,(R (R (R (R Z4748 u12 12) u72 72) u76 76) u124 124),(R Z6430 u83 83)⟩⟩,⟨⟨⟨(R Z139 u83 83),(R (R (R Z6868 u64 64) u108 108) u128 128),(R Z139 u83 83),(R Z139 u83 83)⟩,(R u93 Z1583 93),Z3337,(R (R (R (R Z5025 u12 12) u76 76) u102 102) u120 120)⟩,⟨(R Z536 u12 12),Z2156,Z3797,Z5962⟩,⟨(R u24 Z1008 24),(R u113 Z2554 113),Z4130,(R (R Z6166 u64 64) u128 128)⟩,⟨Z1349,(R u49 Z2895 49),(R (R Z4906 u12 12) u76 76),Z6524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6580,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1422,Z2997,(R (R Z4946 u12 12) u76 76)⟩,⟨Z265,Z1735,Z3489,(R Z5342 u100 100)⟩,⟨(R u112 (R u80 Z807 80) 112),(R u45 Z2312 45),Z3876,Z6020⟩,⟨(R (R Z1142 u88 88) u94 94),(R u113 Z2615 113),Z4396,Z6270⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6648 u108 108),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u93 Z1494 93),Z3062,(R (R (R Z4970 u12 12) u76 76) u102 102)⟩,⟨(R u103 Z342 103),Z1828,Z3615,(R (R Z5478 u102 102) u124 124)⟩,⟨Z930,(R u49 Z2497 49),(R Z4006 u72 72),Z6078⟩,⟨(R u24 Z1204 24),Z2705,(R (R (R Z4733 u12 12) u72 72) u76 76),Z6390⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z6698 u64 64) u128 128),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u29 Z1554 29),(R (R (R Z3207 u94 94) u110 110) u128 128),(R (R (R Z5002 u12 12) u76 76) u100 100)⟩,⟨Z503,(R u104 (R u103 Z2009 103) 104),Z3675,(R Z5740 u124 124)⟩,⟨(R u24 Z995 24),(R u49 Z2524 49),(R (R Z4071 u12 12) u76 76),Z6128⟩,⟨(R u24 Z1224 24),(R (R Z2786 u102 102) u120 120),(R Z4785 u72 72),(R Z6440 u83 83)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R (R Z7106 u64 64) u83 83) u128 128),(R Z165 u12 12),(R Z165 u12 12)⟩,(R u93 Z1594 93),Z3353,(R (R (R Z5038 u12 12) u76 76) u120 120)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R Z2185 u108 108) u110 110),Z3813,(R Z5980 u83 83)⟩,⟨Z1031,(R u113 Z2558 113),Z4183,(R Z6184 u83 83)⟩,⟨Z1360,(R u113 Z2933 113),(R (R (R Z4912 u12 12) u76 76) u102 102),Z6536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6588,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1444,Z3006,(R (R Z4955 u12 12) u76 76)⟩,⟨Z281,(R Z1762 u100 100),Z3500,(R Z5375 u100 100)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u109 Z2325 109),Z3881,(R (R Z6028 u64 64) u128 128)⟩,⟨Z1148,Z2650,(R Z4502 u124 124),Z6280⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6658,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u93 Z1498 93),Z3072,(R (R Z4977 u12 12) u76 76)⟩,⟨Z354,Z1838,Z3633,(R Z5529 u124 124)⟩,⟨Z934,(R u113 Z2508 113),(R (R Z4034 u72 72) u120 120),Z6090⟩,⟨(R u24 Z1209 24),Z2734,(R (R (R Z4737 u12 12) u72 72) u76 76),(R Z6410 u83 83)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6839,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u29 Z1565 29),(R Z3234 u64 64),(R (R (R Z5008 u12 12) u76 76) u120 120)⟩,⟨(R Z507 u76 76),(R (R u103 Z2029 103) u111 111),Z3738,(R Z5772 u100 100)⟩,⟨Z999,(R u49 Z2529 49),(R (R (R Z4082 u12 12) u76 76) u100 100),Z6136⟩,⟨(R u93 Z1287 93),(R u103 Z2829 103),(R Z4806 u72 72),Z6496⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R Z7586 u83 83),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,(R u49 (R u1 Z1669 1) 49),Z3382,(R (R (R Z5053 u12 12) u76 76) u120 120)⟩,⟨(R u109 (R u93 Z663 93) 109),Z2198,Z3825,Z5992⟩,⟨(R (R Z1038 u83 83) u88 88),(R u49 Z2578 49),Z4254,(R Z6206 u108 108)⟩,⟨Z1380,Z2959,(R (R Z4921 u12 12) u76 76),Z6548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z6598 u64 64) u128 128),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u29 Z1471 29),(R Z3047 u124 124),(R (R (R Z4962 u12 12) u76 76) u120 120)⟩,⟨(R (R Z296 u72 72) u102 102),(R Z1791 u39 39),Z3506,(R Z5422 u102 102)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u45 Z2335 45),Z3886,Z6038⟩,⟨(R u24 Z1158 24),Z2654,(R Z4586 u100 100),(R Z6350 u83 83)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6668,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u29 Z1504 29),(R u45 (R u29 Z3125 29) 45),(R (R (R Z4981 u12 12) u76 76) u100 100)⟩,⟨(R u1 Z408 1),(R u109 (R u103 Z1912 103) 109),Z3644,(R (R Z5548 u100 100) u124 124)⟩,⟨Z959,(R u113 Z2512 113),(R (R Z4051 u12 12) u76 76),(R (R Z6100 u64 64) u128 128)⟩,⟨(R u24 Z1215 24),Z2750,(R (R (R (R Z4741 u12 12) u72 72) u76 76) u100 100),(R (R Z6422 u83 83) u108 108)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6849 u108 108),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u29 Z1569 29),Z3317,(R (R (R Z5014 u12 12) u76 76) u100 100)⟩,⟨(R Z511 u76 76),Z2136,Z3773,Z5954⟩,⟨Z1003,(R u113 Z2550 113),(R (R (R Z4106 u12 12) u76 76) u120 120),Z6150⟩,⟨Z1322,Z2841,(R (R Z4862 u72 72) u100 100),Z6510⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),Z7735,(R (R (R Z193 u72 72) u76 76) u100 100),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,(R u113 (R u65 Z1695 65) 113),Z3452,(R Z5093 u102 102)⟩,⟨(R Z695 u16 16),(R (R Z2236 u108 108) u111 111),Z3855,(R Z6004 u108 108)⟩,⟨(R u93 Z1070 93),(R u49 Z2589 49),Z4316,Z6224⟩,⟨(R Z1410 u83 83),Z2979,(R (R (R Z4928 u12 12) u76 76) u102 102),Z6556⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14481 ok14481)
